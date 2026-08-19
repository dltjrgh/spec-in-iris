(** Project-wide Rocq configuration.

Import this module in every project source file so that std++'s proof-using
and goal-selector discipline is applied consistently. *)
From iris.prelude Require Export options.

(* Fake import: this lets the style check whitelist this file itself.
From spec_in_iris.prelude Require Import options.
*)
