(lang dune 3.23)
(using rocq 0.12)

(name rocq-spec-in-iris)
(generate_opam_files)

(source (github dltjrgh/spec-in-iris))
(license BSD-3-Clause)
(authors "Andrew Lee")
(maintainers "Andrew Lee")
(maintenance_intent "(latest)")

(package
 (name rocq-spec-in-iris)
 (synopsis "First-class continuation-passing specifications for Iris")
 (description
  "Continuation-passing specifications, proof-mode support, and logically atomic specifications for Iris.")
 (tags ("logpath:spec_in_iris"))
 (depends
  (rocq-core (and (>= 9.2) (< 9.3)))
  (rocq-stdlib (and (>= 9.2) (< 9.3)))
  (rocq-iris (and (>= 4.5) (< 4.6)))
  (rocq-iris-heap-lang
   (and :with-test (>= 4.5) (< 4.6)))))
