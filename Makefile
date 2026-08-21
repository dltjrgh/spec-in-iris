SHELL := /bin/sh
.DEFAULT_GOAL := all

# Permit local customization without selecting a toolchain implicitly.
-include Makefile.local

EXPECTED_ROCQ_SERIES := 9.2
OPAM ?= opam
OPAMFLAGS ?=

# COQBIN is the conventional override understood by rocq makefile. Normalize
# it here and add the trailing slash only when invoking a generated Makefile.
override COQBIN := $(patsubst %/,%,$(strip $(COQBIN)))
ROCQ := $(if $(COQBIN),$(COQBIN)/rocq,rocq)
SUBMAKE_COQBIN := $(if $(COQBIN),$(COQBIN)/,)

# _CoqProject is the source of truth for the installed library. Examples and
# tests are explicit check-only inputs so that manifest drift is detectable.
CORE_COQFILES := $(filter %.v,$(shell sed -e 's/[[:space:]]*\#.*//' _CoqProject))
CHECK_COQFILES := \
	theories/examples/increment.v \
	theories/examples/read_or_write.v \
	theories/examples/faa.v \
	theories/examples/faa_clients.v \
	theories/examples/faa_receipt.v \
	theories/tests/dsl.v \
	theories/tests/proofmode.v \
	theories/tests/assumptions.v
ALL_COQFILES := $(CORE_COQFILES) $(CHECK_COQFILES)
OPAMFILES := $(wildcard *.opam)

all: Makefile.coq
	+@$(MAKE) --no-print-directory -f Makefile.coq \
		COQBIN="$(SUBMAKE_COQBIN)" all
.PHONY: all

install: Makefile.coq
	+@$(MAKE) --no-print-directory -f Makefile.coq \
		COQBIN="$(SUBMAKE_COQBIN)" install
.PHONY: install

# Generate both files with the selected tool on every entry through this
# wrapper. This prevents configuration from another Rocq installation from
# being reused silently.
Makefile.coq: _CoqProject Makefile preflight FORCE
	"$(ROCQ)" makefile -f _CoqProject -o $@

Makefile.check: _CoqProject Makefile preflight FORCE
	"$(ROCQ)" makefile -f _CoqProject -o $@ $(CHECK_COQFILES)

preflight:
	@set -eu; \
	if ! command -v "$(ROCQ)" >/dev/null 2>&1; then \
		echo "ERROR: Rocq was not found: $(ROCQ)" >&2; \
		echo "Hint: run make through the intended switch, for example:" >&2; \
		echo "  opam exec --switch=. -- make" >&2; \
		exit 1; \
	fi; \
	version=$$("$(ROCQ)" --print-version 2>/dev/null | awk 'NR == 1 { print $$1 }'); \
	case "$$version" in \
		$(EXPECTED_ROCQ_SERIES)|$(EXPECTED_ROCQ_SERIES).*) ;; \
		*) \
			echo "ERROR: spec-in-iris requires Rocq $(EXPECTED_ROCQ_SERIES).x; found $$version." >&2; \
			echo "Hint: run make through a Rocq $(EXPECTED_ROCQ_SERIES) opam switch." >&2; \
			exit 1 ;; \
	esac
.PHONY: preflight

check: check-manifest check-source check-docs Makefile.coq Makefile.check
	+@$(MAKE) --no-print-directory -f Makefile.check \
		COQBIN="$(SUBMAKE_COQBIN)" all
	+@$(MAKE) --no-print-directory -f Makefile.check \
		COQBIN="$(SUBMAKE_COQBIN)" validate
	@set -eu; \
	audit_output=$$(mktemp); \
	trap 'rm -f "$$audit_output"' EXIT HUP INT TERM; \
	if ! "$(ROCQ)" repl -q -batch -Q theories spec_in_iris \
		-l theories/tests/assumptions.v >"$$audit_output" 2>&1; then \
		cat "$$audit_output" >&2; \
		exit 1; \
	fi; \
	closed=$$(grep -c '^Closed under the global context$$' "$$audit_output" || true); \
	if [ "$$closed" -ne 15 ]; then \
		echo "ERROR: expected 15 closed assumption audits, found $$closed." >&2; \
		cat "$$audit_output" >&2; \
		exit 1; \
	fi; \
	echo "ASSUMPTIONS 15 closed declarations"
	@$(OPAM) lint $(OPAMFILES)
	+@set -eu; \
	stage=$$(mktemp -d); \
	trap 'rm -rf "$$stage"' EXIT HUP INT TERM; \
	$(MAKE) --no-print-directory -f Makefile.coq \
		COQBIN="$(SUBMAKE_COQBIN)" all >/dev/null; \
	$(MAKE) --no-print-directory -f Makefile.coq \
		COQBIN="$(SUBMAKE_COQBIN)" DESTDIR="$$stage" install >/dev/null; \
	for source in $(CORE_COQFILES); do \
		relative=$$(printf '%s\n' "$$source" | sed 's|^theories/||'); \
		object=$$(printf '%s\n' "$$relative" | sed 's|\.v$$|.vo|'); \
		if ! find "$$stage" -type f \
			-path "*/user-contrib/spec_in_iris/$$relative" -print -quit | grep -q .; then \
			echo "ERROR: staged install is missing $$relative." >&2; \
			exit 1; \
		fi; \
		if ! find "$$stage" -type f \
			-path "*/user-contrib/spec_in_iris/$$object" -print -quit | grep -q .; then \
			echo "ERROR: staged install is missing $$object." >&2; \
			exit 1; \
		fi; \
	done; \
	source_count=$$(find "$$stage" -type f -name '*.v' \
		-path '*/user-contrib/spec_in_iris/*' -print | wc -l | tr -d '[:space:]'); \
	object_count=$$(find "$$stage" -type f -name '*.vo' \
		-path '*/user-contrib/spec_in_iris/*' -print | wc -l | tr -d '[:space:]'); \
	if [ "$$source_count" -ne $(words $(CORE_COQFILES)) ] || \
	   [ "$$object_count" -ne $(words $(CORE_COQFILES)) ]; then \
		echo "ERROR: staged install contains an unexpected module set." >&2; \
		exit 1; \
	fi; \
	if find "$$stage" -type f \
		\( -path '*/spec_in_iris/examples/*' -o -path '*/spec_in_iris/tests/*' \) \
		-print -quit | grep -q .; then \
		echo "ERROR: staged install contains examples or tests." >&2; \
		exit 1; \
	fi; \
	echo "INSTALL-CHECK $(words $(CORE_COQFILES)) public modules"
.PHONY: check

test: check
.PHONY: test

check-manifest:
	@set -eu; \
	expected=$$(mktemp); \
	actual=$$(mktemp); \
	trap 'rm -f "$$expected" "$$actual"' EXIT HUP INT TERM; \
	printf '%s\n' $(ALL_COQFILES) | LC_ALL=C sort >"$$expected"; \
	find theories -type f -name '*.v' -print | LC_ALL=C sort >"$$actual"; \
	if [ $(words $(CORE_COQFILES)) -ne 6 ] || \
	   [ $(words $(CHECK_COQFILES)) -ne 8 ] || \
	   ! diff -u "$$expected" "$$actual"; then \
		echo "ERROR: the Rocq source manifest must contain 6 public and 8 check-only modules." >&2; \
		exit 1; \
	fi
.PHONY: check-manifest

check-source:
	@set -eu; \
	bad=0; \
	for file in $(ALL_COQFILES); do \
		if grep -nH -E '(^|[^[:alnum:]_])(Admitted|admit|Abort|give_up)([^[:alnum:]_]|$$)' "$$file"; then \
			bad=1; \
		fi; \
		if grep -nH -E '^[[:space:]]*(Axiom|Parameter)[[:space:]]' "$$file"; then \
			bad=1; \
		fi; \
	done; \
	if [ "$$bad" -ne 0 ]; then \
		echo "ERROR: placeholder proofs or global assumptions were found." >&2; \
		exit 1; \
	fi; \
	audit_files=$$(grep -l 'Print Assumptions' $(ALL_COQFILES) || true); \
	if [ "$$audit_files" != 'theories/tests/assumptions.v' ]; then \
		echo "ERROR: Print Assumptions must occur only in theories/tests/assumptions.v." >&2; \
		printf '%s\n' "$$audit_files" >&2; \
		exit 1; \
	fi
.PHONY: check-source

check-docs:
	@set -eu; \
	if grep -RIn \
		--exclude-dir=.git --exclude-dir=_opam \
		--exclude='Makefile.coq*' --exclude='Makefile.check*' \
		'COMPLETION[.]md' .; then \
		echo "ERROR: stale references to the removed completion record remain." >&2; \
		exit 1; \
	fi; \
	links=$$(grep -oE '\]\([^)]*\)' README.md | sed -e 's/^](//' -e 's/).*$$//' | LC_ALL=C sort -u); \
	for link in $$links; do \
		path=$$(printf '%s\n' "$$link" | sed 's/#.*$$//'); \
		if [ -z "$$path" ]; then continue; fi; \
		case "$$path" in http://*|https://*|mailto:*) continue ;; esac; \
		if [ ! -e "$$path" ]; then \
			echo "ERROR: README.md links to missing path: $$path" >&2; \
			exit 1; \
		fi; \
	done
.PHONY: check-docs

deps:
	$(OPAM) install . --deps-only --with-test $(OPAMFLAGS)
.PHONY: deps

# Backwards-compatible aliases; dependency management itself is opam-native.
builddep build-dep: deps
.PHONY: builddep build-dep

clean:
	@find theories -type f \
		\( -name '*.d' -o -name '*.vo' -o -name '*.vos' -o -name '*.vok' \
		-o -name '*.vio' -o -name '*.glob' -o -name '*.aux' -o -name '*.cache' \
		-o -name '*.prof.json' -o -name '*.prof.json.gz' -o -name '*.timing*' \) \
		-print -delete
	@find theories -depth -path '*/.coq-native/*' -print -delete
	@find theories -depth -type d -name .coq-native -print -delete
	@rm -f Makefile.coq Makefile.coq.conf .Makefile.coq.d \
		Makefile.check Makefile.check.conf .Makefile.check.d \
		.lia.cache .nia.cache .filestoinstall .hasfile META \
		all.glob all.ps all-gal.ps all.pdf all-gal.pdf \
		time-of-build.log time-of-build-before.log time-of-build-after.log \
		time-of-build-pretty.log time-of-build-both.log
	@rm -rf html mlihtml
.PHONY: clean

# Forward auxiliary Rocq targets (for example, vos or html) to the public
# project only. Explicit targets above are never forwarded.
%: Makefile.coq phony
	+@$(MAKE) --no-print-directory -f Makefile.coq \
		COQBIN="$(SUBMAKE_COQBIN)" $@
phony: ;
.PHONY: phony FORCE
FORCE:

# Prevent the forwarding rule from trying to remake project inputs.
Makefile Makefile.local Makefile.coq.local Makefile.check.local \
_CoqProject $(OPAMFILES):: ;
