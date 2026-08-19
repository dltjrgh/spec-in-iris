# Default target
all: Makefile.coq
	+@$(MAKE) -f Makefile.coq all
.PHONY: all

# Permit local customization
-include Makefile.local

# Prefer the Rocq tools of the ambient opam switch over unrelated Rocq
# installations earlier in PATH. Override by setting COQBIN (trailing slash).
COQBIN ?= $(if $(OPAM_SWITCH_PREFIX),$(OPAM_SWITCH_PREFIX)/bin/,)
export COQBIN

# Forward most targets to Makefile.coq (with some trick to make this phony)
%: Makefile.coq phony
	+@$(MAKE) -f Makefile.coq $@
phony: ;
.PHONY: phony

clean: Makefile.coq
	+@$(MAKE) -f Makefile.coq clean
	@# Make sure not to enter the `_opam` folder.
	find theories/ \( -name "*.d" -o -name "*.vo" -o -name "*.vo[sk]" -o -name "*.aux" -o -name "*.cache" -o -name "*.glob" -o -name "*.vio" \) -print -delete || true
	rm -f Makefile.coq Makefile.coq.conf .Makefile.coq.d .lia.cache builddep/*
.PHONY: clean

# Create Makefile.coq. _CoqProject is tracked and hand-curated.
Makefile.coq: _CoqProject Makefile
	"$(COQBIN)rocq" makefile -f _CoqProject -o Makefile.coq $(EXTRA_COQFILES)

# Install build-dependencies (Actris fake-package pinning: keeps opam holding
# the constraints so `opam upgrade` cannot break the build)
OPAMFILES=$(wildcard *.opam)
BUILDDEPFILES=$(addsuffix -builddep.opam, $(addprefix builddep/,$(basename $(OPAMFILES))))

builddep/%-builddep.opam: %.opam Makefile
	@echo "# Creating builddep package for $<."
	@mkdir -p builddep
	@sed <$< -E 's/^(build|install|remove):.*/\1: []/; s/"(.*)"(.*= *version.*)$$/"\1-builddep"\2/;' >$@

builddep-opamfiles: $(BUILDDEPFILES)
.PHONY: builddep-opamfiles

builddep: builddep-opamfiles
	@echo "# Installing builddep packages."
	@opam install $(OPAMFLAGS) $(BUILDDEPFILES)
.PHONY: builddep

build-dep: builddep
.PHONY: build-dep

Makefile Makefile.local _CoqProject $(OPAMFILES):: ;
