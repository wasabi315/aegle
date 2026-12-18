# TODO

- Lifting the domain restriction
  - Isomorphism over another isomorphism?
  - Maybe related: Unifiers as equivalences: Proof-Relevant Unification of Dependently Typed Data (Cockx et al. 2016)

- More graceful way of searching up to generalisation
  - Current: non-deterministically instantiate Pis of library types
  - Instantiate only (truely) dependent functions?

- Come up with additional arguments for function arguments
  - e.g. nat-elim generalises nat-rec. However, our algorithm cannot identify them currently, because the induction cases have different arities.

  ```agda
  nat-elim : (P : Nat -> Type) -> P 0 -> ((n : Nat) -> P n -> P (suc n)) -> (n : Nat) -> P n
  nat-rec : (A : Type) -> A -> (A -> A) -> Nat -> A
  ```

- Allow permutation when one side of a constraint is headed by a metavar
  - Wait for other constraints mandating the permutation?

- Matching compatibility is not transitive

  Here `M(query, item)` means that `item` matches `query`. Both examples below
  were checked against the standard-library-2.3 PostgreSQL index. In each
  case, the two adjacent matches succeed, while the composed match fails.
  - Higher-order non-pattern constraint (`Fin.cast` / `subst`)

    ```agda
    q0 = (m n : Nat) ->
         _≡_ Nat (_+_ m n) (_+_ n m) ->
         Fin (_+_ m n) -> Fin (_+_ n m)

    q1 = (m n : Nat) ->
         _≡_ Nat m n -> Fin m -> Fin n
         -- Data.Fin.cast

    q2 = (A : Set) (P : A -> Set) (x y : A) ->
         _≡_ A x y -> P x -> P y
         -- normalised Relation.Binary.PropositionalEquality.subst
    ```

    ```text
    M(q0, q1) = success
      solution: λ m n -> cast (_+_ m n) (_+_ n m)

    M(q1, q2) = success
      solution: subst Nat (λ x -> Fin x)

    M(q0, q2) = failure
    ```

    In the direct match, the equality first fixes the indices and matching the
    transported value then requires solving

    ```text
    ?P (_+_ m n) =? Fin (_+_ m n)
    ```

    The explicit argument to `?P` is not a bare bound variable, so inversion
    rejects the constraint as outside the higher-order pattern fragment. The
    intermediate `Fin.cast` type instead exposes `?P x =? Fin x`, which solves
    `P := Fin` while `x` is rigid.

  - Flex domain becomes a Sigma after another constraint (`snoc` / `cons`)

    ```agda
    q0 = (X Y : Set) ->
         List (X × Y) -> X -> Y -> List (X × Y)

    q1 = (A : Set) -> List A -> A -> List A
         -- Data.List._∷ʳ_

    q2 = (A : Set) -> A -> List A -> List A
         -- Data.List._∷_
    ```

    ```text
    M(q0, q1) = success
      solution: λ X Y xs x y -> xs ∷ʳ (x , y)

    M(q1, q2) = success
      by Pi permutation

    M(q0, q2) = failure
    ```

    This failure does not involve non-pattern unification. In `M(q0, q1)`,
    matching `List ?A` against `List (X × Y)` first solves the nullary meta
    `?A := X × Y`; the following `?A` domain is then visibly a Sigma and can
    be curried into the `X` and `Y` domains.

    In `M(q0, q2)`, the `?A` domain occurs first. The available top-level query
    domains are `List (X × Y)`, `X`, and `Y`, not `X × Y`. The matcher
    eagerly solves `?A` from one of those domains and cannot delay it until the
    later `List ?A` constraint reveals that `?A` is a Sigma. The cons candidate
    passes feature filtering but is recorded as missed by the matcher.

- more determinisitic search
  - topological sort domains/projections by dependencies + some ordering between types
  - count arities

- Pruning cannot be undone
  - Or, by pruning, we COMMIT to the states where the metavariable does not uses the pruned parameters

- unfold things realated to eta-records in RHS

- track library name and version
- newtype for _canonical_ qualified names
- fix bug in tracking reexports from instantiated modules
  - 'open public'ing instantiated modules are ImportedNS
- include 'raw' data ctor name in exports
  - e.g.) 'Agda.Builtin.Nat.suc' -> 'Agda.Builtin.Nat.Nat.suc'
  - 'open public'ed record fields as well

- `(m n o p : Nat) → _<_ m n -> _<_ o p -> _<_ (_*_ m o) (_*_ n p)` timeout <- took 6sec
- `(m n o p : Nat) -> _<_ m n -> _<_ o p -> _<_ (_*_ m o) (_*_ n p)` <- took 13sec
  - took a substantial amout of time for trying to match items that won't match

- argument completion

- `(m n : Nat) → _≡_ Nat (_*_ m n) 1 → _≡_ Nat m 1` does not match trustMe

- Eagerly trying to work under the leading (truely dependent) pis of query
  make impossible to find solutions

```agda
query = (A B : Set) -> (A -> B) -> A -> B
item = (A : Set) (P : A -> Set) (x : A) -> P x -> P x

only going under (A : Set)
   ?0 : (A : Set) -> Set, ?1 : (A : Set) -> ?0 A -> Set
|  A : Set
|- (B : Set) -> (A -> B) -> A -> B ?= (x : ?0 A) -> ?1 A x -> ?1 A x
                                patterns!  ^^^^     ^^^^^^    ^^^^^^
    => find solution: ?0 A = Set, ?1 A B = A -> B!
       Indeed, (x : ?0 A) -> ?1 A x -> ?1 A x
             = (x : Set) -> (A -> x) -> (A -> x)
             = (B : Set) -> (A -> B) -> (A -> B)

going under (A B : Set)
   ?0 : (A B : Set) -> Set, ?1 : (A B : Set) -> ?0 A B -> Set, ?2 : (A B : Set) -> ?0 A B
|  A : Set, B : Set
|- (A -> B) -> A -> B ?= ?1 A B (?2 A B) -> ?1 A B (?2 A B)
          non-patterns!  ^^^^^^^^^^^^^^^    ^^^^^^^^^^^^^^^
    => cannot find solution in pattern unification
    there are multiple incomparable solutions
      - ?0 _ = Set, ?1 A B _ = A -> B, ?2 unconstrained
      - ?0 _ = Set, ?1 A _ B = A -> B, ?2 _ B = B
      - ?0 _ = Set, ?1 _ B A = A -> B, ?2 A _ = A
```

- Considering (x : A) -> ?0 x, solving ?0 x with (y : ?1 x) -> ?2 x y
  would create a possiblity for permutation with pruning ?1 x = ?3
  (y : ?3) (x : A) -> ?2 x y

- For (x : ?0) -> B x, after solving ?0 with (y : ?1) \* ?2 y
  the term is no longer normal, and we should normalise it to
  (y : ?1) (y2 : ?2 y) -> B (y , y2)

- From "AC-Unification of Higher-Order Patterns" paper
  - flexible-flexible equation `A : U, B : U |- ?0 A B = ?0 B A` is nullary!
    - Sol 0 : `?0 A B = ?1`
    - Sol 1 : `?0 A B = ?1 (?2 A B * ?2 B A)`
    - Sol 2 : `?0 A B = ?1 (?2 A B *?2 B A) (?3 A B* ?3 B A)`
    - ...
    - Sol\_{n+1} is strictly more general than Sol_n
    - So we keep as _constraints_ FF equations of the form `?0 sp = ?1 sp'` where sp ~perm~ sp'
  - Other solutions using function types
    - Sol 1 : `?0 A B = ?1 (?2 A B -> ?2 B A -> ?3)
    - Sol 2 : `?0 A B = ?1 (?2 A B -> ?2 B A -> ?3) (?4 A B -> ?4 B A -> ?5)

- Arity filter is broken
  - Doesn't take into account that instantiation reduces arity
  - Filters out `+-comm` for the query `: (m n o : Nat) -> _≡_ Nat (_+_ 0 (_+_ m (_+_ n o))) (_+_ (_+_ m (_+_ n o)) 0)`
  - Why?: In HM, forall and function are different entities. We can compute arity just by counting the number of function arrows. In DTT, pi types can serve both roles. How can we only count "function arrow like" pis?
