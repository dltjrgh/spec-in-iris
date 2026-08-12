# The hand-written Makefile is the source of truth for the Rocq project.
COQMODULE := spec_in_iris
COQPROJECT := _CoqProject
COQMAKEFILE := Makefile.coq

# Prefer all Rocq tools from the active opam switch over unrelated tools that
# happen to occur earlier in PATH. COQBIN can still be overridden explicitly.
COQBIN ?= $(if $(OPAM_SWITCH_PREFIX),$(OPAM_SWITCH_PREFIX)/bin,)

# Permit local customization.
-include Makefile.local

COQBIN_NORMALIZED := $(patsubst %/,%,$(COQBIN))
COQBIN_FOR_SUBMAKE := $(if $(COQBIN_NORMALIZED),$(COQBIN_NORMALIZED)/,)
ROCQ ?= $(if $(COQBIN_NORMALIZED),$(COQBIN_NORMALIZED)/rocq,rocq)

.DEFAULT_GOAL := all

all: $(COQMAKEFILE)
	+@$(MAKE) --no-print-directory -f $(COQMAKEFILE) \
		COQBIN="$(COQBIN_FOR_SUBMAKE)" all
.PHONY: all

# Generate the project description consumed by rocq makefile and editor tools.
$(COQPROJECT): Makefile
	@printf '%s\n' \
		'-Q theories $(COQMODULE)' \
		'-arg -w -arg -notation-overridden' \
		'-arg -w -arg -redundant-canonical-projection' \
		'-arg -w -arg -notation-incompatible-prefix' \
		'theories' > $@.tmp
	@mv $@.tmp $@

project: $(COQPROJECT)
.PHONY: project

# Regenerate version-specific build rules whenever the project is built.
$(COQMAKEFILE): Makefile $(COQPROJECT) FORCE
	$(ROCQ) makefile -f $(COQPROJECT) -o $(COQMAKEFILE) $(EXTRA_COQFILES)

FORCE:
.PHONY: FORCE

# Forward targets such as install, html, and individual .vo files.
%: $(COQMAKEFILE) phony
	+@$(MAKE) --no-print-directory -f $(COQMAKEFILE) \
		COQBIN="$(COQBIN_FOR_SUBMAKE)" $@
phony: ;
.PHONY: phony

# Cleaning should not generate project files just to remove them.
clean:
	+@if test -f $(COQPROJECT) \
		&& test -f $(COQMAKEFILE) \
		&& test -f Makefile.coq.conf; then \
		$(MAKE) --no-print-directory -f $(COQMAKEFILE) \
			COQBIN="$(COQBIN_FOR_SUBMAKE)" clean; \
	fi
	find theories -type f \( -name "*.d" -o -name "*.vo" -o -name "*.vos" -o -name "*.vok" -o -name "*.vio" -o -name "*.aux" -o -name "*.cache" -o -name "*.glob" \) -print -delete
	rm -f $(COQPROJECT) $(COQMAKEFILE) Makefile.coq.conf .Makefile.coq.d .lia.cache
.PHONY: clean

# Install dependencies directly from the local package. Once a lock file
# exists, use it automatically so repeated setup resolves the same graph.
LOCKED_OPAMFILES := $(wildcard *.opam.locked)

builddep:
	@opam install $(OPAMFLAGS) -y --deps-only \
		$(if $(LOCKED_OPAMFILES),--locked,) .
.PHONY: builddep

build-dep: builddep
.PHONY: build-dep

Makefile Makefile.local $(wildcard *.opam):: ;
