-- Numerals as they occur in number-theoretic libraries, e.g. the ML-DSA
-- modulus minus two.
module Literals where

open import Agda.Builtin.Nat

data Box : Nat → Set where
  box : (n : Nat) → Box n

small : Box 3 → Box 3
small b = b

large : Box 8380415 → Box 8380415
large b = b
