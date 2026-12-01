import OMAReductions.R_opg_4_flow_conjecture_R1

-- Step opg-4-flow-conjecture.R1.H1: hypothesis H1 of reduction opg-4-flow-conjecture.R1
-- Credit: @hjamet

open OMA.S_opg_4_flow_conjecture

/-!
## Computable Tables & Decision Witnesses (before open Classical so decide uses computable instances)
-/

section Computable

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  decide +revert

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  decide +revert

-- Triangle parity lift table verified by decide on ZMod 2
private def triMin (pa pb pc : ZMod 2) : Finset (Fin 3) :=
  if pa = 1 ∧ pb = 1 then {0}
  else if pb = 1 ∧ pc = 1 then {1}
  else if pa = 1 ∧ pc = 1 then {2}
  else ∅

private def triMax (pa pb pc : ZMod 2) : Finset (Fin 3) :=
  Finset.univ \ triMin pa pb pc

private def triPick (pa₁ pb₁ pc₁ pa₂ pb₂ pc₂ : ZMod 2) : Finset (Fin 3) × Finset (Fin 3) :=
  if pa₁ = 0 ∧ pb₁ = 0 ∧ pc₁ = 0 then (Finset.univ, triMin pa₂ pb₂ pc₂)
  else if pa₂ = 0 ∧ pb₂ = 0 ∧ pc₂ = 0 then (triMin pa₁ pb₁ pc₁, Finset.univ)
  else if pa₁ = pa₂ ∧ pb₁ = pb₂ ∧ pc₁ = pc₂ then (triMin pa₁ pb₁ pc₁, triMax pa₂ pb₂ pc₂)
  else (triMax pa₁ pb₁ pc₁, triMax pa₂ pb₂ pc₂)

private def triPar (A : Finset (Fin 3)) : ZMod 2 × ZMod 2 × ZMod 2 :=
  ((if (0 : Fin 3) ∈ A then 1 else 0) + (if (2 : Fin 3) ∈ A then 1 else 0),
   (if (0 : Fin 3) ∈ A then 1 else 0) + (if (1 : Fin 3) ∈ A then 1 else 0),
   (if (1 : Fin 3) ∈ A then 1 else 0) + (if (2 : Fin 3) ∈ A then 1 else 0))

private lemma triPick_spec :
    ∀ pa₁ pb₁ pc₁ pa₂ pb₂ pc₂ : ZMod 2,
      pa₁ + pb₁ + pc₁ = 0 → pa₂ + pb₂ + pc₂ = 0 →
      let res := triPick pa₁ pb₁ pc₁ pa₂ pb₂ pc₂
      res.1 ∪ res.2 = Finset.univ ∧
      triPar res.1 = (pa₁, pb₁, pc₁) ∧
      triPar res.2 = (pa₂, pb₂, pc₂) := by
  decide

-- Parallel edge parity lift table verified by decide on ZMod 2
private def parPick (p₁ p₂ : ZMod 2) : Finset (Fin 2) × Finset (Fin 2) :=
  if p₁ = 0 ∧ p₂ = 0 then (Finset.univ, ∅)
  else if p₁ = 1 ∧ p₂ = 0 then ({0}, Finset.univ)
  else if p₁ = 0 ∧ p₂ = 1 then (Finset.univ, {1})
  else ({0}, {1})

private def parPar (A : Finset (Fin 2)) : ZMod 2 :=
  (if (0 : Fin 2) ∈ A then 1 else 0) + (if (1 : Fin 2) ∈ A then 1 else 0)

private lemma parPick_spec :
    ∀ p₁ p₂ : ZMod 2,
      let res := parPick p₁ p₂
      res.1 ∪ res.2 = Finset.univ ∧ parPar res.1 = p₁ ∧ parPar res.2 = p₂ := by
  decide

-- Computable spanning Eulerian subgraph checker
private def pairEq {n : ℕ} (p q : Fin n × Fin n) : Bool :=
  (p.1 == q.1 && p.2 == q.2) || (p.1 == q.2 && p.2 == q.1)

private def noDupEdges {n : ℕ} : List (Fin n × Fin n) → Bool
  | [] => true
  | p :: rest => !(rest.any (pairEq p)) && noDupEdges rest

private def reachStep {n : ℕ} (edges : List (Fin n × Fin n)) (vis : Fin n → Bool) (v : Fin n) : Bool :=
  vis v || edges.any (fun p => (p.1 == v && vis p.2) || (p.2 == v && vis p.1))

private def reachN {n : ℕ} (edges : List (Fin n × Fin n)) : ℕ → (Fin n → Bool) → (Fin n → Bool)
  | 0, vis => vis
  | k + 1, vis => reachN edges k (reachStep edges vis)

private def checkEvenSpanning {n : ℕ} (hn : 0 < n) (adj : Fin n → Fin n → Bool)
    (edges : List (Fin n × Fin n)) : Bool :=
  edges.all (fun p => p.1 != p.2 && adj p.1 p.2) &&
  noDupEdges edges &&
  (List.finRange n).all (fun v => (edges.countP (fun p => p.1 == v || p.2 == v)) % 2 == 0) &&
  (List.finRange n).all (fun v => reachN edges n (fun x => x == ⟨0, hn⟩) v)

private def cycEdges {n : ℕ} (L : List (Fin n)) : List (Fin n × Fin n) :=
  match L with
  | [] => []
  | a :: rest => L.zip (rest ++ [a])

-- Canonical R-graph classifiers for |R| = 3 and |R| = 4 via decide
private def adj3Of (e01 e02 e12 : Bool) (i j : Fin 3) : Bool :=
  if (i == 0 && j == 1) || (i == 1 && j == 0) then e01
  else if (i == 0 && j == 2) || (i == 2 && j == 0) then e02
  else if (i == 1 && j == 2) || (i == 2 && j == 1) then e12
  else false

private def cnt3 (e01 e02 e12 : Bool) : ℕ :=
  (if e01 then 1 else 0) + (if e02 then 1 else 0) + (if e12 then 1 else 0)

private def perms3 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]

private def applyP3 (p : Fin 3 × Fin 3 × Fin 3) (i : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => p.1
  | 1 => p.2.1
  | _ => p.2.2

private lemma canon3_edge1 :
    ∀ e01 e02 e12 : Bool, cnt3 e01 e02 e12 = 1 →
      perms3.any (fun p =>
        adj3Of e01 e02 e12 (applyP3 p 0) (applyP3 p 1) &&
        !(adj3Of e01 e02 e12 (applyP3 p 0) (applyP3 p 2)) &&
        !(adj3Of e01 e02 e12 (applyP3 p 1) (applyP3 p 2))) = true := by
  decide

private lemma perms3_inj :
    perms3.all (fun p => p.1 != p.2.1 && p.1 != p.2.2 && p.2.1 != p.2.2) = true := by
  decide

private def adj4Of (e01 e02 e03 e12 e13 e23 : Bool) (i j : Fin 4) : Bool :=
  if (i == 0 && j == 1) || (i == 1 && j == 0) then e01
  else if (i == 0 && j == 2) || (i == 2 && j == 0) then e02
  else if (i == 0 && j == 3) || (i == 3 && j == 0) then e03
  else if (i == 1 && j == 2) || (i == 2 && j == 1) then e12
  else if (i == 1 && j == 3) || (i == 3 && j == 1) then e13
  else if (i == 2 && j == 3) || (i == 3 && j == 2) then e23
  else false

private def cnt4 (e01 e02 e03 e12 e13 e23 : Bool) : ℕ :=
  (if e01 then 1 else 0) + (if e02 then 1 else 0) + (if e03 then 1 else 0) +
  (if e12 then 1 else 0) + (if e13 then 1 else 0) + (if e23 then 1 else 0)

private def tf4 (e01 e02 e03 e12 e13 e23 : Bool) : Bool :=
  !(e01 && e02 && e12) && !(e01 && e03 && e13) && !(e02 && e03 && e23) && !(e12 && e13 && e23)

private def perms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
   (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
   (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
   (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

private def applyP4 (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | _ => p.2.2.2

private def is2K2 (f : Fin 4 → Fin 4 → Bool) : Bool :=
  f 0 1 && !(f 0 2) && !(f 0 3) && !(f 1 2) && !(f 1 3) && f 2 3

private def isP3K1 (f : Fin 4 → Fin 4 → Bool) : Bool :=
  f 0 1 && !(f 0 2) && !(f 0 3) && f 1 2 && !(f 1 3) && !(f 2 3)

private def isK13 (f : Fin 4 → Fin 4 → Bool) : Bool :=
  !(f 0 1) && !(f 0 2) && f 0 3 && !(f 1 2) && f 1 3 && f 2 3

private def isP4 (f : Fin 4 → Fin 4 → Bool) : Bool :=
  f 0 1 && !(f 0 2) && !(f 0 3) && f 1 2 && !(f 1 3) && f 2 3

private lemma canon4_edge23 :
    ∀ e01 e02 e03 e12 e13 e23 : Bool,
      tf4 e01 e02 e03 e12 e13 e23 = true →
      (cnt4 e01 e02 e03 e12 e13 e23 = 2 ∨ cnt4 e01 e02 e03 e12 e13 e23 = 3) →
      perms4.any (fun p =>
        let g := fun i j => adj4Of e01 e02 e03 e12 e13 e23 (applyP4 p i) (applyP4 p j)
        is2K2 g || isP3K1 g || isK13 g || isP4 g) = true := by
  decide

private lemma perms4_inj :
    perms4.all (fun p =>
      p.1 != p.2.1 && p.1 != p.2.2.1 && p.1 != p.2.2.2 &&
      p.2.1 != p.2.2.1 && p.2.1 != p.2.2.2 && p.2.2.1 != p.2.2.2) = true := by
  decide

-- Fast adjacency and validity predicates for canonical (n, d, rEdges, pairs, choices) layouts
private def mkAdj {n : ℕ} [NeZero n] (d : ℕ) (rEdges : List (Fin n × Fin n))
    (pairs : List (Fin n × Fin n)) (choices : List ℕ) (u v : Fin n) : Bool :=
  (u.val == 0 && 1 ≤ v.val && v.val ≤ d) ||
  (v.val == 0 && 1 ≤ u.val && u.val ≤ d) ||
  rEdges.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) ||
  (List.finRange d).any (fun i =>
    let x : ℕ := i.val + 1
    let pr := pairs.getD (choices.getD i.val 0) (0, 0)
    (u.val == x && (v == pr.1 || v == pr.2)) ||
    (v.val == x && (u == pr.1 || u == pr.2)))

private def degR {n : ℕ} [NeZero n] (d : ℕ) (rEdges pairs : List (Fin n × Fin n))
    (choices : List ℕ) (v : Fin n) : ℕ :=
  rEdges.countP (fun e => e.1 == v || e.2 == v) +
  (List.finRange d).countP (fun i =>
    let pr := pairs.getD (choices.getD i.val 0) (0, 0)
    pr.1 == v || pr.2 == v)

private def validFast {n : ℕ} [NeZero n] (d : ℕ) (rVerts : List (Fin n))
    (rEdges pairs : List (Fin n × Fin n)) (choices : List ℕ) : Bool :=
  rVerts.all (fun v => let k := degR d rEdges pairs choices v; 3 ≤ k && k ≤ d) &&
  rEdges.all (fun e => degR d rEdges pairs choices e.1 == 3 || degR d rEdges pairs choices e.2 == 3)

-- 4 constant witnesses for |R| = 2 (K_{3, d}, n = 6, 7, 8, 9)
private def adjK3d (n : ℕ) (u v : Fin n) : Bool :=
  let d := n - 3
  ((u.val == 0 || u.val == d + 1 || u.val == d + 2) && (1 ≤ v.val && v.val ≤ d)) ||
  ((v.val == 0 || v.val == d + 1 || v.val == d + 2) && (1 ≤ u.val && u.val ≤ d))

private def witK33 : List (Fin 6 × Fin 6) := cycEdges [0, 1, 4, 2, 5, 3]
private def witK34 : List (Fin 7 × Fin 7) := cycEdges [0, 1, 5, 2] ++ cycEdges [0, 3, 6, 4]
private def witK35 : List (Fin 8 × Fin 8) := cycEdges [0, 1, 6, 2, 7, 3] ++ cycEdges [6, 4, 7, 5]
private def witK36 : List (Fin 9 × Fin 9) := cycEdges [0, 1, 7, 2, 8, 3] ++ cycEdges [0, 4, 8, 5, 7, 6]

private lemma check_K33 : checkEvenSpanning (by decide : 0 < 6) (adjK3d 6) witK33 = true := by decide
private lemma check_K34 : checkEvenSpanning (by decide : 0 < 7) (adjK3d 7) witK34 = true := by decide
private lemma check_K35 : checkEvenSpanning (by decide : 0 < 8) (adjK3d 8) witK35 = true := by decide
private lemma check_K36 : checkEvenSpanning (by decide : 0 < 9) (adjK3d 9) witK36 = true := by decide

-- Family 1: (8, 4), |E(R)| = 1: R = {5, 6, 7}, edge (5, 6), pairs [(5,7), (6,7)]
private def wit_8_4_e1 (c0 c1 c2 c3 : Fin 2) : List (Fin 8 × Fin 8) :=
  let cs : List (Fin 8 × Fin 2) := [(1, c0), (2, c1), (3, c2), (4, c3)]
  let n0 := (cs.filter (fun p => p.2 == 0)).map Prod.fst
  let n1 := (cs.filter (fun p => p.2 == 1)).map Prod.fst
  cycEdges [0, n0.getD 0 0, 5, n0.getD 1 0, 7, n1.getD 0 0, 6, n1.getD 1 0]

private lemma check_8_4_e1 :
    ∀ c0 c1 c2 c3 : Fin 2,
      let cs := [c0.val, c1.val, c2.val, c3.val]
      validFast (n := 8) 4 [5, 6, 7] [(5, 6)] [(5, 7), (6, 7)] cs = true →
      checkEvenSpanning (by decide : 0 < 8)
        (mkAdj (n := 8) 4 [(5, 6)] [(5, 7), (6, 7)] cs) (wit_8_4_e1 c0 c1 c2 c3) = true := by
  decide

-- Family 2: (9, 5), |E(R)| = 1: R = {6, 7, 8}, edge (6, 7), pairs [(6,8), (7,8)]
private def wit_9_5_e1 (c0 c1 c2 c3 c4 : Fin 2) : List (Fin 9 × Fin 9) :=
  let cs : List (Fin 9 × Fin 2) := [(1, c0), (2, c1), (3, c2), (4, c3), (5, c4)]
  let n0 := (cs.filter (fun p => p.2 == 0)).map Prod.fst
  let n1 := (cs.filter (fun p => p.2 == 1)).map Prod.fst
  if n0.length == 3 then
    cycEdges [0, n0.getD 0 0, 6, n0.getD 2 0] ++
    cycEdges [0, n0.getD 1 0, 8, n1.getD 0 0, 7, n1.getD 1 0]
  else
    cycEdges [0, n1.getD 0 0, 7, n1.getD 2 0] ++
    cycEdges [0, n1.getD 1 0, 8, n0.getD 0 0, 6, n0.getD 1 0]

private lemma check_9_5_e1 :
    ∀ c0 c1 c2 c3 c4 : Fin 2,
      let cs := [c0.val, c1.val, c2.val, c3.val, c4.val]
      validFast (n := 9) 5 [6, 7, 8] [(6, 7)] [(6, 8), (7, 8)] cs = true →
      checkEvenSpanning (by decide : 0 < 9)
        (mkAdj (n := 9) 5 [(6, 7)] [(6, 8), (7, 8)] cs) (wit_9_5_e1 c0 c1 c2 c3 c4) = true := by
  decide

-- Family 3: (9, 5), |E(R)| = 0: R = {6, 7, 8}, pairs [(6,7), (6,8), (7,8)]
private def wit_9_5_e0 (c0 c1 c2 c3 c4 : Fin 3) : List (Fin 9 × Fin 9) :=
  let cs : List (Fin 9 × Fin 3) := [(1, c0), (2, c1), (3, c2), (4, c3), (5, c4)]
  let p0 := (cs.filter (fun p => p.2 == 0)).map Prod.fst
  let p1 := (cs.filter (fun p => p.2 == 1)).map Prod.fst
  let p2 := (cs.filter (fun p => p.2 == 2)).map Prod.fst
  if p2.length == 1 then
    cycEdges [0, p0.getD 0 0, 7, p2.getD 0 0, 8, p1.getD 0 0] ++
    cycEdges [0, p0.getD 1 0, 6, p1.getD 1 0]
  else if p1.length == 1 then
    cycEdges [0, p0.getD 0 0, 6, p1.getD 0 0, 8, p2.getD 0 0] ++
    cycEdges [0, p0.getD 1 0, 7, p2.getD 1 0]
  else
    cycEdges [0, p1.getD 0 0, 6, p0.getD 0 0, 7, p2.getD 0 0] ++
    cycEdges [0, p1.getD 1 0, 8, p2.getD 1 0]

private lemma check_9_5_e0 :
    ∀ c0 c1 c2 c3 c4 : Fin 3,
      let cs := [c0.val, c1.val, c2.val, c3.val, c4.val]
      validFast (n := 9) 5 [6, 7, 8] [] [(6, 7), (6, 8), (7, 8)] cs = true →
      checkEvenSpanning (by decide : 0 < 9)
        (mkAdj (n := 9) 5 [] [(6, 7), (6, 8), (7, 8)] cs) (wit_9_5_e0 c0 c1 c2 c3 c4) = true := by
  decide

-- Family 4: (8, 3), K_{1,3}: R = {4, 5, 6, 7}, edges (4,7),(5,7),(6,7), pairs [(4,5),(4,6),(5,6)]
private def wit_8_3_k13 (c0 c1 c2 : Fin 3) : List (Fin 8 × Fin 8) :=
  let cs : List (Fin 8 × Fin 3) := [(1, c0), (2, c1), (3, c2)]
  let p0 := (cs.filter (fun p => p.2 == 0)).map Prod.fst
  let p1 := (cs.filter (fun p => p.2 == 1)).map Prod.fst
  let p2 := (cs.filter (fun p => p.2 == 2)).map Prod.fst
  cycEdges [0, p0.getD 0 0, 5, p2.getD 0 0, 6, 7, 4, p1.getD 0 0]

private lemma check_8_3_k13 :
    ∀ c0 c1 c2 : Fin 3,
      let cs := [c0.val, c1.val, c2.val]
      validFast (n := 8) 3 [4, 5, 6, 7] [(4, 7), (5, 7), (6, 7)] [(4, 5), (4, 6), (5, 6)] cs = true →
      checkEvenSpanning (by decide : 0 < 8)
        (mkAdj (n := 8) 3 [(4, 7), (5, 7), (6, 7)] [(4, 5), (4, 6), (5, 6)] cs)
        (wit_8_3_k13 c0 c1 c2) = true := by
  decide

-- Family 5: (8, 3), P_4: R = {4, 5, 6, 7}, edges (4,5),(5,6),(6,7), pairs [(4,6),(5,7),(4,7)]
private def wit_8_3_p4 (c0 c1 c2 : Fin 3) : List (Fin 8 × Fin 8) :=
  let cs : List (Fin 8 × Fin 3) := [(1, c0), (2, c1), (3, c2)]
  let p0 := (cs.filter (fun p => p.2 == 0)).map Prod.fst
  let p1 := (cs.filter (fun p => p.2 == 1)).map Prod.fst
  let p2 := (cs.filter (fun p => p.2 == 2)).map Prod.fst
  cycEdges [0, p1.getD 0 0, 5, 4, p2.getD 0 0, 7, 6, p0.getD 0 0]

private lemma check_8_3_p4 :
    ∀ c0 c1 c2 : Fin 3,
      let cs := [c0.val, c1.val, c2.val]
      validFast (n := 8) 3 [4, 5, 6, 7] [(4, 5), (5, 6), (6, 7)] [(4, 6), (5, 7), (4, 7)] cs = true →
      checkEvenSpanning (by decide : 0 < 8)
        (mkAdj (n := 8) 3 [(4, 5), (5, 6), (6, 7)] [(4, 6), (5, 7), (4, 7)] cs)
        (wit_8_3_p4 c0 c1 c2) = true := by
  decide

-- Family 6: (9, 4), K_{1,3}: R = {5, 6, 7, 8}, edges (5,8),(6,8),(7,8), pairs [(5,6),(5,7),(6,7)]
private def wit_9_4_k13 (c0 c1 c2 c3 : Fin 3) : List (Fin 9 × Fin 9) :=
  let cs : List (Fin 9 × Fin 3) := [(1, c0), (2, c1), (3, c2), (4, c3)]
  let p0 := (cs.filter (fun p => p.2 == 0)).map Prod.fst
  let p1 := (cs.filter (fun p => p.2 == 1)).map Prod.fst
  let p2 := (cs.filter (fun p => p.2 == 2)).map Prod.fst
  if p0.length == 2 then
    cycEdges [0, p0.getD 0 0, 5, p0.getD 1 0] ++
    cycEdges [0, p1.getD 0 0, 7, 8, 6, p2.getD 0 0]
  else if p1.length == 2 then
    cycEdges [0, p1.getD 0 0, 5, p1.getD 1 0] ++
    cycEdges [0, p0.getD 0 0, 6, 8, 7, p2.getD 0 0]
  else
    cycEdges [0, p2.getD 0 0, 6, p2.getD 1 0] ++
    cycEdges [0, p0.getD 0 0, 5, 8, 7, p1.getD 0 0]

private lemma check_9_4_k13 :
    ∀ c0 c1 c2 c3 : Fin 3,
      let cs := [c0.val, c1.val, c2.val, c3.val]
      validFast (n := 9) 4 [5, 6, 7, 8] [(5, 8), (6, 8), (7, 8)] [(5, 6), (5, 7), (6, 7)] cs = true →
      checkEvenSpanning (by decide : 0 < 9)
        (mkAdj (n := 9) 4 [(5, 8), (6, 8), (7, 8)] [(5, 6), (5, 7), (6, 7)] cs)
        (wit_9_4_k13 c0 c1 c2 c3) = true := by
  decide

-- Family 7: (9, 4), P_4: R = {5, 6, 7, 8}, edges (5,6),(6,7),(7,8), pairs [(5,7),(6,8),(5,8)]
private def wit_9_4_p4 (c0 c1 c2 c3 : Fin 3) : List (Fin 9 × Fin 9) :=
  let cs : List (Fin 9 × Fin 3) := [(1, c0), (2, c1), (3, c2), (4, c3)]
  let p0 := (cs.filter (fun p => p.2 == 0)).map Prod.fst
  let p1 := (cs.filter (fun p => p.2 == 1)).map Prod.fst
  let p2 := (cs.filter (fun p => p.2 == 2)).map Prod.fst
  if p2.length == 2 then
    cycEdges [0, p2.getD 0 0, 5, p0.getD 0 0, 7, 6, p1.getD 0 0, 8, p2.getD 1 0]
  else if p0.length == 2 then
    cycEdges [0, p0.getD 0 0, 5, p2.getD 0 0, 8, p1.getD 0 0, 6, 7, p0.getD 1 0]
  else
    cycEdges [0, p1.getD 0 0, 8, p2.getD 0 0, 5, p0.getD 0 0, 7, 6, p1.getD 1 0]

private lemma check_9_4_p4 :
    ∀ c0 c1 c2 c3 : Fin 3,
      let cs := [c0.val, c1.val, c2.val, c3.val]
      validFast (n := 9) 4 [5, 6, 7, 8] [(5, 6), (6, 7), (7, 8)] [(5, 7), (6, 8), (5, 8)] cs = true →
      checkEvenSpanning (by decide : 0 < 9)
        (mkAdj (n := 9) 4 [(5, 6), (6, 7), (7, 8)] [(5, 7), (6, 8), (5, 8)] cs)
        (wit_9_4_p4 c0 c1 c2 c3) = true := by
  decide

-- Family 8: (9, 4), 2 K_2: R = {5, 6, 7, 8}, edges (5,6),(7,8), pairs [(5,7),(5,8),(6,7),(6,8)]
private def wit_9_4_2k2 (c0 c1 c2 c3 : Fin 4) : List (Fin 9 × Fin 9) :=
  let cs : List (Fin 9 × Fin 4) := [(1, c0), (2, c1), (3, c2), (4, c3)]
  let p0 := (cs.filter (fun p => p.2 == 0)).map Prod.fst
  let p1 := (cs.filter (fun p => p.2 == 1)).map Prod.fst
  let p2 := (cs.filter (fun p => p.2 == 2)).map Prod.fst
  let p3 := (cs.filter (fun p => p.2 == 3)).map Prod.fst
  if p0.length == 2 then
    cycEdges [0, p0.getD 0 0, 5, 6, p3.getD 0 0] ++
    cycEdges [0, p0.getD 1 0, 7, 8, p3.getD 1 0]
  else if p1.length == 2 then
    cycEdges [0, p1.getD 0 0, 5, 6, p2.getD 0 0] ++
    cycEdges [0, p1.getD 1 0, 8, 7, p2.getD 1 0]
  else
    cycEdges [0, p0.getD 0 0, 5, p1.getD 0 0, 8, 7, p2.getD 0 0, 6, p3.getD 0 0]

private lemma check_9_4_2k2 :
    ∀ c0 c1 c2 c3 : Fin 4,
      let cs := [c0.val, c1.val, c2.val, c3.val]
      validFast (n := 9) 4 [5, 6, 7, 8] [(5, 6), (7, 8)] [(5, 7), (5, 8), (6, 7), (6, 8)] cs = true →
      checkEvenSpanning (by decide : 0 < 9)
        (mkAdj (n := 9) 4 [(5, 6), (7, 8)] [(5, 7), (5, 8), (6, 7), (6, 8)] cs)
        (wit_9_4_2k2 c0 c1 c2 c3) = true := by
  decide

-- Family 9: (9, 4), P_3 + K_1: R = {5, 6, 7, 8}, edges (5,6),(6,7), pairs [(5,7),(5,8),(6,8),(7,8)]
private def wit_9_4_p3k1 (c0 c1 c2 c3 : Fin 4) : List (Fin 9 × Fin 9) :=
  let cs : List (Fin 9 × Fin 4) := [(1, c0), (2, c1), (3, c2), (4, c3)]
  let p0 := (cs.filter (fun p => p.2 == 0)).map Prod.fst
  let p1 := (cs.filter (fun p => p.2 == 1)).map Prod.fst
  let p2 := (cs.filter (fun p => p.2 == 2)).map Prod.fst
  let p3 := (cs.filter (fun p => p.2 == 3)).map Prod.fst
  cycEdges [0, p1.getD 0 0, 5, 6, p2.getD 0 0, 8, p3.getD 0 0, 7, p0.getD 0 0]

private lemma check_9_4_p3k1 :
    ∀ c0 c1 c2 c3 : Fin 4,
      let cs := [c0.val, c1.val, c2.val, c3.val]
      validFast (n := 9) 4 [5, 6, 7, 8] [(5, 6), (6, 7)] [(5, 7), (5, 8), (6, 8), (7, 8)] cs = true →
      checkEvenSpanning (by decide : 0 < 9)
        (mkAdj (n := 9) 4 [(5, 6), (6, 7)] [(5, 7), (5, 8), (6, 8), (7, 8)] cs)
        (wit_9_4_p3k1 c0 c1 c2 c3) = true := by
  decide

end Computable

section ClassicalProof
open Classical

/-!
## Layer 1 & Layer 2: ZMod 2 Eulerian edge-sets, unit flows, 4-flows, and Supereulerian lift
-/

section Layer1

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private def inc (tail head : E → V) (e : E) (v : V) : ZMod 2 :=
  (if head e = v then 1 else 0) + (if tail e = v then 1 else 0)

private def degPar (tail head : E → V) (C : Finset E) (v : V) : ZMod 2 :=
  ∑ e ∈ C, inc tail head e v

private def IsEvenSet (tail head : E → V) (C : Finset E) : Prop :=
  ∀ v : V, degPar tail head C v = 0

private def TwoEulerianCover (tail head : E → V) : Prop :=
  ∃ C₁ C₂ : Finset E, IsEvenSet tail head C₁ ∧ IsEvenSet tail head C₂ ∧ C₁ ∪ C₂ = Finset.univ

private lemma inc_loop (tail head : E → V) {e : E} (h : tail e = head e) (v : V) :
    inc tail head e v = 0 := by
  unfold inc
  rw [h]
  exact zmod2_add_self _

private lemma sum_inc_eq_zero (tail head : E → V) (e : E) :
    ∑ v : V, inc tail head e v = 0 := by
  unfold inc
  rw [Finset.sum_add_distrib]
  simp [zmod2_add_self]

private lemma sum_degPar_eq_zero (tail head : E → V) (C : Finset E) :
    ∑ v : V, degPar tail head C v = 0 := by
  unfold degPar
  rw [Finset.sum_comm]
  simp [sum_inc_eq_zero]

private lemma degPar_union_disjoint (tail head : E → V) {A B : Finset E}
    (h : Disjoint A B) (v : V) :
    degPar tail head (A ∪ B) v = degPar tail head A v + degPar tail head B v := by
  unfold degPar
  exact Finset.sum_union h

private lemma degPar_sdiff (tail head : E → V) {A B : Finset E}
    (h : B ⊆ A) (v : V) :
    degPar tail head (A \ B) v = degPar tail head A v + degPar tail head B v := by
  have h1 : A = (A \ B) ∪ B := (Finset.sdiff_union_of_subset h).symm
  have h2 : Disjoint (A \ B) B := Finset.sdiff_disjoint
  have h3 : degPar tail head A v = degPar tail head (A \ B) v + degPar tail head B v := by
    conv_lhs => rw [h1]
    exact degPar_union_disjoint tail head h2 v
  calc degPar tail head (A \ B) v
      = degPar tail head (A \ B) v + (degPar tail head B v + degPar tail head B v) := by
        rw [zmod2_add_self, add_zero]
    _ = (degPar tail head (A \ B) v + degPar tail head B v) + degPar tail head B v := by
        rw [add_assoc]
    _ = degPar tail head A v + degPar tail head B v := by rw [← h3]

private lemma degPar_symmDiff (tail head : E → V) (A B : Finset E) (v : V) :
    degPar tail head (symmDiff A B) v = degPar tail head A v + degPar tail head B v := by
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hdisj : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr (fun e h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
  rw [hsd, degPar_union_disjoint tail head hdisj]
  have hA : degPar tail head A v = degPar tail head (A \ B) v + degPar tail head (A ∩ B) v := by
    have := degPar_union_disjoint tail head (Finset.disjoint_sdiff_inter A B) v
    rwa [Finset.sdiff_union_inter] at this
  have hB : degPar tail head B v = degPar tail head (B \ A) v + degPar tail head (A ∩ B) v := by
    have := degPar_union_disjoint tail head (Finset.disjoint_sdiff_inter B A) v
    rw [Finset.sdiff_union_inter, Finset.inter_comm] at this
    exact this
  rw [hA, hB]
  calc degPar tail head (A \ B) v + degPar tail head (B \ A) v
      = degPar tail head (A \ B) v + degPar tail head (B \ A) v +
          (degPar tail head (A ∩ B) v + degPar tail head (A ∩ B) v) := by
        rw [zmod2_add_self, add_zero]
    _ = degPar tail head (A \ B) v + degPar tail head (A ∩ B) v +
          (degPar tail head (B \ A) v + degPar tail head (A ∩ B) v) := by ring

private lemma degPar_erase (tail head : E → V) {C : Finset E} {e : E} (he : e ∈ C) (v : V) :
    degPar tail head (C.erase e) v = degPar tail head C v + inc tail head e v := by
  have hsub : {e} ⊆ C := Finset.singleton_subset_iff.mpr he
  have her : C.erase e = C \ {e} := (Finset.sdiff_singleton_eq_erase e C).symm
  rw [her, degPar_sdiff tail head hsub]
  simp [degPar]

private def netFlow (tail head : E → V) (f : E → ℤ) (v : V) : ℤ :=
  ∑ e : E, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))

private lemma netFlow_add (tail head : E → V) (f g : E → ℤ) (v : V) :
    netFlow tail head (fun e => f e + g e) v = netFlow tail head f v + netFlow tail head g v := by
  unfold netFlow
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

private lemma netFlow_smul (tail head : E → V) (c : ℤ) (f : E → ℤ) (v : V) :
    netFlow tail head (fun e => c * f e) v = c * netFlow tail head f v := by
  unfold netFlow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

private lemma netFlow_single (tail head : E → V) (e₀ : E) (c : ℤ) (v : V) :
    netFlow tail head (fun e => if e = e₀ then c else 0) v =
      (if head e₀ = v then c else 0) - (if tail e₀ = v then c else 0) := by
  unfold netFlow
  rw [Finset.sum_eq_single e₀]
  · simp
  · intro e _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ e₀)).elim

private lemma isConservative_iff_netFlow (tail head : E → V) (f : E → ℤ) :
    (∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
      ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e) ↔
    ∀ v : V, netFlow tail head f v = 0 := by
  constructor <;> intro h v
  · unfold netFlow
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, sub_eq_zero]
    exact h v
  · have hv := h v
    unfold netFlow at hv
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, sub_eq_zero] at hv
    exact hv

private def stepEnd (tail head : E → V) (e : E) (b : Bool) : V × V :=
  if b then (tail e, head e) else (head e, tail e)

private inductive IsWalk (tail head : E → V) (C : Finset E) : V → V → List (E × Bool) → Prop
  | nil {u : V} : IsWalk tail head C u u []
  | cons {u w v : V} {e : E} {b : Bool} {L : List (E × Bool)}
      (he : e ∈ C) (hs : stepEnd tail head e b = (u, w))
      (hL : IsWalk tail head C w v L) : IsWalk tail head C u v ((e, b) :: L)

private lemma isWalk_append_split {tail head : E → V} {C : Finset E} {u v : V}
    {P Q : List (E × Bool)} (h : IsWalk tail head C u v (P ++ Q)) :
    ∃ x : V, IsWalk tail head C u x P ∧ IsWalk tail head C x v Q := by
  induction P generalizing u with
  | nil => exact ⟨u, IsWalk.nil, h⟩
  | cons a rest ih =>
    cases h with
    | cons he hs hrest =>
      obtain ⟨x, hP, hQ⟩ := ih hrest
      exact ⟨x, IsWalk.cons he hs hP, hQ⟩

private lemma isWalk_edges_subset {tail head : E → V} {C : Finset E} {u v : V}
    {L : List (E × Bool)} (h : IsWalk tail head C u v L) :
    ∀ e ∈ L.map Prod.fst, e ∈ C := by
  induction h with
  | nil => intro e he; simp at he
  | cons he1 _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | hrest
    · exact he1
    · exact ih e hrest

private lemma isWalk_nodup {tail head : E → V} {C : Finset E} {u v : V}
    {L : List (E × Bool)} (h : IsWalk tail head C u v L) :
    ∃ L' : List (E × Bool), IsWalk tail head C u v L' ∧ (L'.map Prod.fst).Nodup := by
  induction h with
  | nil => exact ⟨[], IsWalk.nil, List.nodup_nil⟩
  | @cons u w v e b L he hs hL ih =>
    obtain ⟨L', hL', hnd⟩ := ih
    by_cases hmem : e ∈ L'.map Prod.fst
    · obtain ⟨⟨e', b'⟩, hmem', he_eq⟩ := List.mem_map.mp hmem
      dsimp only at he_eq
      subst he_eq
      obtain ⟨P, Q, rfl⟩ := List.mem_iff_append.mp hmem'
      obtain ⟨x, _, hQ0⟩ := isWalk_append_split hL'
      cases hQ0 with
      | @cons _ y _ _ _ _ he' hs' hQ =>
        have hndQ : (((e', b') :: Q).map Prod.fst).Nodup := by
          rw [List.map_append] at hnd
          exact (List.nodup_append.mp hnd).2.1
        by_cases hbb : b = b'
        · subst hbb
          have hx : x = u := (Prod.mk.inj (hs'.symm.trans hs)).1
          subst hx
          exact ⟨(e', b) :: Q, IsWalk.cons he' hs' hQ, hndQ⟩
        · have hy : y = u := by
            unfold stepEnd at hs hs'
            cases b <;> cases b' <;> simp_all
          subst hy
          exact ⟨Q, hQ, (List.nodup_cons.mp hndQ).2⟩
    · exact ⟨(e, b) :: L', IsWalk.cons he hs hL', List.nodup_cons.mpr ⟨hmem, hnd⟩⟩

private def walkFlow : List (E × Bool) → E → ℤ
  | [], _ => 0
  | (e', b) :: rest, e => (if e = e' then (if b then 1 else -1) else 0) + walkFlow rest e

private lemma walkFlow_eq_zero_of_not_mem (L : List (E × Bool)) {e : E}
    (h : e ∉ L.map Prod.fst) : walkFlow L e = 0 := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨e', b⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [walkFlow, h.1, ih h.2]

private lemma walkFlow_abs_one_of_mem {L : List (E × Bool)} (hnd : (L.map Prod.fst).Nodup)
    {e : E} (h : e ∈ L.map Prod.fst) : |walkFlow L e| = 1 := by
  induction L with
  | nil => simp at h
  | cons p rest ih =>
    rcases p with ⟨e', b⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.mem_cons] at h
    rcases h with rfl | hrest
    · simp only [walkFlow, ↓reduceIte, walkFlow_eq_zero_of_not_mem rest hnd.1, add_zero]
      cases b <;> norm_num
    · have hne : e ≠ e' := fun heq => hnd.1 (heq ▸ hrest)
      simp only [walkFlow, hne, ↓reduceIte, zero_add]
      exact ih hnd.2 hrest

private lemma netFlow_walkFlow {tail head : E → V} {C : Finset E} {u v : V}
    {L : List (E × Bool)} (h : IsWalk tail head C u v L) (x : V) :
    netFlow tail head (walkFlow L) x = (if x = v then 1 else 0) - (if x = u then 1 else 0) := by
  induction h with
  | nil => simp [netFlow, walkFlow]
  | @cons u w v e b rest he hs hrest ih =>
    have hfun : walkFlow ((e, b) :: rest) =
        fun e' => (if e' = e then (if b then 1 else -1) else 0) + walkFlow rest e' := rfl
    rw [hfun, netFlow_add, netFlow_single, ih]
    unfold stepEnd at hs
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hs ⊢
      rcases hs with ⟨hhead, htail⟩
      rw [hhead, htail]
      simp only [@eq_comm _ u x, @eq_comm _ w x]
      split_ifs <;> ring
    · simp only [↓reduceIte, Prod.mk.injEq] at hs ⊢
      rcases hs with ⟨htail, hhead⟩
      rw [htail, hhead]
      simp only [@eq_comm _ u x, @eq_comm _ w x]
      split_ifs <;> ring

private lemma degPar_of_unit_flow (tail head : E → V) (W : Finset E) (f : E → ℤ)
    (h1 : ∀ e ∈ W, |f e| = 1) (h0 : ∀ e ∉ W, f e = 0) (v : V) :
    degPar tail head W v = (netFlow tail head f v : ZMod 2) := by
  unfold degPar netFlow
  rw [Int.cast_sum]
  rw [← Finset.sum_subset (Finset.subset_univ W)]
  · apply Finset.sum_congr rfl
    intro e he
    have hf : (f e : ZMod 2) = 1 := by
      have habs := h1 e he
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp habs with hf1 | hf1 <;>
        simp [hf1]
    unfold inc
    push_cast
    split_ifs <;> simp [hf, zmod2_add_self]
  · intro e _ hnot
    simp [h0 e hnot]

private lemma exists_walk_of_even_erase {tail head : E → V} {C : Finset E}
    (heven : IsEvenSet tail head C) {e₀ : E} (he₀ : e₀ ∈ C) (_hnl : tail e₀ ≠ head e₀) :
    ∃ L : List (E × Bool), IsWalk tail head (C.erase e₀) (tail e₀) (head e₀) L := by
  let C' := C.erase e₀
  let R : Finset V := Finset.univ.filter (fun x => ∃ L, IsWalk tail head C' (tail e₀) x L)
  have htR : tail e₀ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[], IsWalk.nil⟩⟩
  have hcat : ∀ {a b c : V} {L₁ L₂ : List (E × Bool)},
      IsWalk tail head C' a b L₁ → IsWalk tail head C' b c L₂ →
      IsWalk tail head C' a c (L₁ ++ L₂) := by
    intro a b c L₁ L₂ h₁ h₂
    induction h₁ with
    | nil => exact h₂
    | cons he1 hs1 _ ih => exact IsWalk.cons he1 hs1 (ih h₂)
  have hsum_R : ∑ x ∈ R, degPar tail head C' x = 0 := by
    unfold degPar
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e he
    have hstep : tail e ∈ R ↔ head e ∈ R := by
      constructor
      · intro hte
        obtain ⟨L, hL⟩ := (Finset.mem_filter.mp hte).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact ⟨L ++ [(e, true)], hcat hL (IsWalk.cons he rfl IsWalk.nil)⟩
      · intro hhe
        obtain ⟨L, hL⟩ := (Finset.mem_filter.mp hhe).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact ⟨L ++ [(e, false)], hcat hL (IsWalk.cons he rfl IsWalk.nil)⟩
    unfold inc
    rw [Finset.sum_add_distrib]
    by_cases hte : tail e ∈ R
    · have hhe : head e ∈ R := hstep.mp hte
      simp [hte, hhe, zmod2_add_self]
    · have hhe : head e ∉ R := fun hh => hte (hstep.mpr hh)
      simp [hte, hhe]
  by_contra hno
  have hhR : head e₀ ∉ R := fun hh => hno (Finset.mem_filter.mp hh).2
  have hval : ∀ x ∈ R, degPar tail head C' x = if x = tail e₀ then 1 else 0 := by
    intro x hx
    rw [degPar_erase tail head he₀, heven x, zero_add]
    unfold inc
    have hxh : head e₀ ≠ x := fun heq => hhR (heq ▸ hx)
    rw [if_neg hxh, zero_add]
    by_cases hxt : x = tail e₀
    · simp [hxt]
    · simp [hxt, Ne.symm hxt]
  have hsum1 : ∑ x ∈ R, degPar tail head C' x = 1 := by
    rw [Finset.sum_congr rfl hval]
    simp [htR]
  rw [hsum_R] at hsum1
  exact zero_ne_one hsum1

private lemma unit_flow_of_even (tail head : E → V) (C : Finset E)
    (heven : IsEvenSet tail head C) :
    ∃ f : E → ℤ, (∀ v : V, netFlow tail head f v = 0) ∧
      (∀ e ∈ C, |f e| = 1) ∧ (∀ e ∉ C, f e = 0) := by
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | _ k ih =>
    by_cases hC : C = ∅
    · subst hC
      exact ⟨fun _ => 0, fun _ => by simp [netFlow], fun _ h => by simp at h, fun _ _ => rfl⟩
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hC
      by_cases hloop : tail e₀ = head e₀
      · let C' := C.erase e₀
        have heven' : IsEvenSet tail head C' := by
          intro v
          rw [degPar_erase tail head he₀, heven v, inc_loop tail head hloop, add_zero]
        have hcard' : C'.card < k := by rw [← hn]; exact Finset.card_erase_lt_of_mem he₀
        obtain ⟨f', hf'c, hf'1, hf'0⟩ := ih C'.card hcard' C' heven' rfl
        refine ⟨fun e => (if e = e₀ then 1 else 0) + f' e, ?_, ?_, ?_⟩
        · intro v
          rw [netFlow_add, netFlow_single, hloop, sub_self, zero_add, hf'c v]
        · intro e he
          by_cases hee : e = e₀
          · subst hee
            have hnot : e ∉ C' := Finset.notMem_erase e C
            simp [hf'0 e hnot]
          · simp [hee, hf'1 e (Finset.mem_erase.mpr ⟨hee, he⟩)]
        · intro e hnot
          have hne : e ≠ e₀ := fun heq => hnot (heq ▸ he₀)
          have hnot' : e ∉ C' := fun hm => hnot (Finset.mem_of_mem_erase hm)
          simp [hne, hf'0 e hnot']
      · obtain ⟨L₀, hL₀⟩ := exists_walk_of_even_erase heven he₀ hloop
        obtain ⟨L, hL, hnd⟩ := isWalk_nodup hL₀
        have hL_sub : ∀ e ∈ L.map Prod.fst, e ∈ C.erase e₀ := isWalk_edges_subset hL
        have he₀_not_L : e₀ ∉ L.map Prod.fst := fun hm =>
          (Finset.mem_erase.mp (hL_sub e₀ hm)).1 rfl
        let W : Finset E := insert e₀ (L.map Prod.fst).toFinset
        have hW_sub : W ⊆ C := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | hmem
          · exact he₀
          · exact Finset.mem_of_mem_erase (hL_sub e (List.mem_toFinset.mp hmem))
        let fW : E → ℤ := fun e => (if e = e₀ then -1 else 0) + walkFlow L e
        have hfWc : ∀ v, netFlow tail head fW v = 0 := by
          intro v
          dsimp only [fW]
          rw [netFlow_add, netFlow_single, netFlow_walkFlow hL]
          simp only [@eq_comm _ (head e₀) v, @eq_comm _ (tail e₀) v]
          split_ifs <;> ring
        have hfW1 : ∀ e ∈ W, |fW e| = 1 := by
          intro e he
          dsimp only [fW]
          rcases Finset.mem_insert.mp he with rfl | hmem
          · simp [walkFlow_eq_zero_of_not_mem L he₀_not_L]
          · have hmL : e ∈ L.map Prod.fst := List.mem_toFinset.mp hmem
            have hne : e ≠ e₀ := fun heq => he₀_not_L (heq ▸ hmL)
            simp [hne, walkFlow_abs_one_of_mem hnd hmL]
        have hfW0 : ∀ e ∉ W, fW e = 0 := by
          intro e hnot
          dsimp only [fW]
          have hne : e ≠ e₀ := fun heq => hnot (heq ▸ Finset.mem_insert_self _ _)
          have hnotL : e ∉ L.map Prod.fst := fun hm =>
            hnot (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hm))
          simp [hne, walkFlow_eq_zero_of_not_mem L hnotL]
        have hWeven : IsEvenSet tail head W := by
          intro v
          rw [degPar_of_unit_flow tail head W fW hfW1 hfW0 v, hfWc v]
          simp
        let C' := C \ W
        have heven' : IsEvenSet tail head C' := by
          intro v
          rw [degPar_sdiff tail head hW_sub, heven v, hWeven v, add_zero]
        have hcard' : C'.card < k := by
          rw [← hn]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro heq
          have hmem : e₀ ∈ C' := by rw [heq]; exact he₀
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self _ _)
        obtain ⟨f', hf'c, hf'1, hf'0⟩ := ih C'.card hcard' C' heven' rfl
        refine ⟨fun e => fW e + f' e, ?_, ?_, ?_⟩
        · intro v; rw [netFlow_add, hfWc v, hf'c v, add_zero]
        · intro e he
          dsimp only
          by_cases heW : e ∈ W
          · have hnot' : e ∉ C' := fun hm => (Finset.mem_sdiff.mp hm).2 heW
            rw [hf'0 e hnot', add_zero]
            exact hfW1 e heW
          · have heC' : e ∈ C' := Finset.mem_sdiff.mpr ⟨he, heW⟩
            rw [hfW0 e heW, zero_add]
            exact hf'1 e heC'
        · intro e hnot
          dsimp only
          have hnotW : e ∉ W := fun hm => hnot (hW_sub hm)
          have hnotC' : e ∉ C' := fun hm => hnot (Finset.mem_sdiff.mp hm).1
          rw [hfW0 e hnotW, hf'0 e hnotC', add_zero]

private lemma flow4_of_twoEulerianCover (tail head : E → V)
    (h : TwoEulerianCover tail head) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f := by
  obtain ⟨C₁, C₂, hE₁, hE₂, hcov⟩ := h
  obtain ⟨f₁, hc₁, h1₁, h0₁⟩ := unit_flow_of_even tail head C₁ hE₁
  obtain ⟨f₂, hc₂, h1₂, h0₂⟩ := unit_flow_of_even tail head C₂ hE₂
  let f : E → ℤ := fun e => 2 * f₁ e + f₂ e
  refine ⟨f, ?_, (isConservative_iff_netFlow tail head f).mpr ?_⟩
  · intro e
    dsimp only [f]
    have hmem : e ∈ C₁ ∪ C₂ := hcov ▸ Finset.mem_univ e
    by_cases h1 : e ∈ C₁ <;> by_cases h2 : e ∈ C₂
    · have ha1 := h1₁ e h1
      have ha2 := h1₂ e h2
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp ha1 with h1e | h1e <;>
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp ha2 with h2e | h2e <;>
        rw [h1e, h2e] <;> norm_num
    · have ha1 := h1₁ e h1
      rw [h0₂ e h2, add_zero]
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp ha1 with h1e | h1e <;>
        rw [h1e] <;> norm_num
    · have ha2 := h1₂ e h2
      rw [h0₁ e h1, mul_zero, zero_add]
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp ha2 with h2e | h2e <;>
        rw [h2e] <;> norm_num
    · exfalso
      rcases Finset.mem_union.mp hmem with h1' | h2'
      · exact h1 h1'
      · exact h2 h2'
  · intro v
    dsimp only [f]
    rw [netFlow_add, netFlow_smul, hc₁ v, hc₂ v]
    ring

private def Supereulerian (tail head : E → V) : Prop :=
  ∃ H : Finset E, IsEvenSet tail head H ∧ ∀ u v : V, ∃ L, IsWalk tail head H u v L

private lemma twoEulerianCover_of_supereulerian (tail head : E → V)
    (hsup : Supereulerian tail head) :
    TwoEulerianCover tail head := by
  obtain ⟨H, hHeven, hHconn⟩ := hsup
  have hfix : ∀ (k : ℕ) (K : Finset E),
      (Finset.univ.filter (fun v => degPar tail head K v ≠ 0)).card = k →
      H ∪ K = Finset.univ →
      ∃ K' : Finset E, IsEvenSet tail head K' ∧ H ∪ K' = Finset.univ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro K hcard hcov
      let oddK := Finset.univ.filter (fun v => degPar tail head K v ≠ 0)
      by_cases h0 : k = 0
      · subst h0
        have hemp : oddK = ∅ := Finset.card_eq_zero.mp hcard
        refine ⟨K, ?_, hcov⟩
        intro v
        by_contra hne
        have hv : v ∈ oddK := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
        rw [hemp] at hv
        exact Finset.notMem_empty v hv
      · have hcard' : oddK.card = k := hcard
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < oddK.card)
        have hu_odd : degPar tail head K u = 1 := by
          have hne := (Finset.mem_filter.mp hu).2
          rcases zmod2_eq_zero_or_one (degPar tail head K u) with h | h
          · exact (hne h).elim
          · exact h
        have hex_v : ∃ v ∈ oddK, v ≠ u := by
          by_contra hno
          push Not at hno
          have hsub : oddK = {u} := by
            ext x
            simp only [Finset.mem_singleton]
            exact ⟨fun hx => hno x hx, fun hx => hx ▸ hu⟩
          have hsum := sum_degPar_eq_zero tail head K
          have hsum' : ∑ x : V, degPar tail head K x = ∑ x ∈ oddK, degPar tail head K x := by
            symm
            apply Finset.sum_subset (Finset.subset_univ oddK)
            intro x _ hx
            by_contra hne
            exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
          rw [hsum', hsub, Finset.sum_singleton, hu_odd] at hsum
          exact one_ne_zero hsum
        obtain ⟨v, hv, hvu⟩ := hex_v
        have hv_odd : degPar tail head K v = 1 := by
          have hne := (Finset.mem_filter.mp hv).2
          rcases zmod2_eq_zero_or_one (degPar tail head K v) with h | h
          · exact (hne h).elim
          · exact h
        obtain ⟨L₀, hL₀⟩ := hHconn u v
        obtain ⟨L, hL, hnd⟩ := isWalk_nodup hL₀
        let P : Finset E := (L.map Prod.fst).toFinset
        have hP_sub : P ⊆ H := fun e he => isWalk_edges_subset hL e (List.mem_toFinset.mp he)
        have hP_par : ∀ x : V, degPar tail head P x =
            (if x = v then 1 else 0) + (if x = u then 1 else 0) := by
          intro x
          rw [degPar_of_unit_flow tail head P (walkFlow L)
            (fun e he => walkFlow_abs_one_of_mem hnd (List.mem_toFinset.mp he))
            (fun e he => walkFlow_eq_zero_of_not_mem L (fun hm => he (List.mem_toFinset.mpr hm))) x]
          rw [netFlow_walkFlow hL x]
          push_cast
          have h11 : (1 : ZMod 2) - 1 = 0 := rfl
          have h01 : (0 : ZMod 2) - 1 = 1 := rfl
          by_cases h1 : x = v <;> by_cases h2 : x = u
          · subst h1; simp [h2, zmod2_add_self, h11]
          · subst h1; simp [h2]
          · subst h2; simp [h1, h01]
          · simp [h1, h2]
        let K₁ := symmDiff K P
        have hcov₁ : H ∪ K₁ = Finset.univ := by
          ext e
          simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          by_cases heH : e ∈ H
          · exact Or.inl heH
          · have heK : e ∈ K := by
              have : e ∈ H ∪ K := hcov ▸ Finset.mem_univ e
              exact (Finset.mem_union.mp this).resolve_left heH
            have henotP : e ∉ P := fun hm => heH (hP_sub hm)
            exact Or.inr (Finset.mem_symmDiff.mpr (Or.inl ⟨heK, henotP⟩))
        have hodd₁ : Finset.univ.filter (fun x => degPar tail head K₁ x ≠ 0) =
            (oddK.erase u).erase v := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, oddK]
          rw [degPar_symmDiff, hP_par]
          by_cases hxv : x = v
          · subst hxv
            simp [hvu, hv_odd, zmod2_add_self]
          · by_cases hxu : x = u
            · subst hxu
              simp [hxv, hu_odd, zmod2_add_self]
            · simp [hxv, hxu]
        have hcard₁ : (Finset.univ.filter (fun x => degPar tail head K₁ x ≠ 0)).card < k := by
          rw [hodd₁, ← hcard]
          have hv_in : v ∈ oddK.erase u := Finset.mem_erase.mpr ⟨hvu, hv⟩
          exact (Finset.card_erase_lt_of_mem hv_in).trans (Finset.card_erase_lt_of_mem hu)
        exact ih _ hcard₁ K₁ rfl hcov₁
  obtain ⟨C₂, hE₂, hcov⟩ := hfix _ (Finset.univ \ H) rfl (by simp)
  exact ⟨H, C₂, hHeven, hE₂, hcov⟩

end Layer1

/-!
## Layer 3: Equivalences and multigraph reductions (loops, parallel edges, deg 0/1/2, triangles)
-/

section Layer3

private lemma twoEulerianCover_of_equiv {V₁ E₁ V₂ E₂ : Type}
    [Fintype V₁] [Fintype E₁] [DecidableEq V₁] [DecidableEq E₁]
    [Fintype V₂] [Fintype E₂] [DecidableEq V₂] [DecidableEq E₂]
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂)
    (tail₁ head₁ : E₁ → V₁) (tail₂ head₂ : E₂ → V₂)
    (ht : ∀ e, tail₂ (eE e) = eV (tail₁ e))
    (hh : ∀ e, head₂ (eE e) = eV (head₁ e))
    (hcov : TwoEulerianCover tail₂ head₂) :
    TwoEulerianCover tail₁ head₁ := by
  obtain ⟨C₁, C₂, hE₁, hE₂, hU⟩ := hcov
  let lift (C : Finset E₂) : Finset E₁ := C.map eE.symm.toEmbedding
  have hpar : ∀ C v, degPar tail₁ head₁ (lift C) v = degPar tail₂ head₂ C (eV v) := by
    intro C v
    unfold degPar lift
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro e _
    unfold inc
    have ht' : tail₁ (eE.symm e) = v ↔ tail₂ e = eV v := by
      have := ht (eE.symm e)
      simp only [Equiv.apply_symm_apply] at this
      rw [this]
      exact eV.injective.eq_iff.symm
    have hh' : head₁ (eE.symm e) = v ↔ head₂ e = eV v := by
      have := hh (eE.symm e)
      simp only [Equiv.apply_symm_apply] at this
      rw [this]
      exact eV.injective.eq_iff.symm
    simp only [Equiv.toEmbedding_apply, ht', hh']
  refine ⟨lift C₁, lift C₂, fun v => ?_, fun v => ?_, ?_⟩
  · rw [hpar]; exact hE₁ (eV v)
  · rw [hpar]; exact hE₂ (eV v)
  · ext e
    simp only [Finset.mem_union, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_univ, iff_true, lift]
    have hmem : eE e ∈ C₁ ∪ C₂ := hU ▸ Finset.mem_univ (eE e)
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact Or.inl ⟨eE e, h1, eE.symm_apply_apply e⟩
    · exact Or.inr ⟨eE e, h2, eE.symm_apply_apply e⟩

private lemma bridgeless_of_equiv {V₁ E₁ V₂ E₂ : Type}
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂)
    (tail₁ head₁ : E₁ → V₁) (tail₂ head₂ : E₂ → V₂)
    (ht : ∀ e, tail₂ (eE e) = eV (tail₁ e))
    (hh : ∀ e, head₂ (eE e) = eV (head₁ e))
    (hbr : Bridgeless tail₁ head₁) :
    Bridgeless tail₂ head₂ := by
  intro e₂
  let e₁ := eE.symm e₂
  have heq : eE e₁ = e₂ := eE.apply_symm_apply e₂
  rw [← heq, ht e₁, hh e₁]
  have hgen : ∀ a b, Relation.ReflTransGen (AdjWithout tail₁ head₁ e₁) a b →
      Relation.ReflTransGen (AdjWithout tail₂ head₂ (eE e₁)) (eV a) (eV b) := by
    intro a b hreach
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      apply Relation.ReflTransGen.tail ih
      obtain ⟨e', he'_ne, hdir⟩ := hstep
      refine ⟨eE e', fun h => he'_ne (eE.injective h), ?_⟩
      rw [ht e', hh e']
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  exact hgen _ _ (hbr e₁)

private lemma bridgeless_contract {V E : Type} [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (hbr : Bridgeless tail head)
    (V' : Type) (φ : V → V') (D : Finset E)
    (hD : ∀ e ∈ D, φ (tail e) = φ (head e)) :
    Bridgeless (fun e : {e : E // e ∉ D} => φ (tail e.1))
      (fun e : {e : E // e ∉ D} => φ (head e.1)) := by
  intro ⟨e, he⟩
  have hgen : ∀ a b, Relation.ReflTransGen (AdjWithout tail head e) a b →
      Relation.ReflTransGen
        (AdjWithout (fun e : {e : E // e ∉ D} => φ (tail e.1))
          (fun e : {e : E // e ∉ D} => φ (head e.1)) ⟨e, he⟩) (φ a) (φ b) := by
    intro a b hreach
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      obtain ⟨e', he'_ne, hdir⟩ := hstep
      by_cases hmem : e' ∈ D
      · have hφ : φ b = φ c := by
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hD e' hmem
          · exact (hD e' hmem).symm
        rwa [← hφ]
      · apply Relation.ReflTransGen.tail ih
        refine ⟨⟨e', hmem⟩, fun h => he'_ne (congrArg Subtype.val h), ?_⟩
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
  exact hgen _ _ (hbr e)

private lemma degPar_contract_eq {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (D : Finset E)
    (V' : Type) [Fintype V'] [DecidableEq V'] (φ : V → V')
    (C' : Finset {e : E // e ∉ D}) (w : V') :
    degPar (fun e : {e : E // e ∉ D} => φ (tail e.1))
      (fun e : {e : E // e ∉ D} => φ (head e.1)) C' w =
    ∑ v ∈ Finset.univ.filter (fun v : V => φ v = w),
      degPar tail head (C'.map (Function.Embedding.subtype _)) v := by
  unfold degPar
  rw [Finset.sum_comm, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  unfold inc
  simp only [Function.Embedding.coe_subtype, Finset.sum_add_distrib]
  have h1 : (∑ v ∈ Finset.univ.filter (fun v : V => φ v = w),
      if head e.1 = v then (1 : ZMod 2) else 0) = if φ (head e.1) = w then 1 else 0 := by
    by_cases h : φ (head e.1) = w
    · rw [if_pos h, Finset.sum_eq_single (head e.1)]
      · simp
      · intro v _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro v hv
      have hne : head e.1 ≠ v := fun heq => h (heq ▸ (Finset.mem_filter.mp hv).2)
      simp [hne]
  have h2 : (∑ v ∈ Finset.univ.filter (fun v : V => φ v = w),
      if tail e.1 = v then (1 : ZMod 2) else 0) = if φ (tail e.1) = w then 1 else 0 := by
    by_cases h : φ (tail e.1) = w
    · rw [if_pos h, Finset.sum_eq_single (tail e.1)]
      · simp
      · intro v _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro v hv
      have hne : tail e.1 ≠ v := fun heq => h (heq ▸ (Finset.mem_filter.mp hv).2)
      simp [hne]
  exact congrArg₂ (· + ·) h1.symm h2.symm

-- Reduction 1: loop deletion
private lemma reduce_loop {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) {e₀ : E} (hloop : tail e₀ = head e₀)
    (hcov : TwoEulerianCover (fun e : {e : E // e ≠ e₀} => tail e.1)
      (fun e : {e : E // e ≠ e₀} => head e.1)) :
    TwoEulerianCover tail head := by
  obtain ⟨C₁, C₂, hE₁, hE₂, hU⟩ := hcov
  let lift (C : Finset {e : E // e ≠ e₀}) : Finset E := C.map (Function.Embedding.subtype _)
  have hpar : ∀ C v, degPar tail head (lift C) v =
      degPar (fun e : {e : E // e ≠ e₀} => tail e.1)
        (fun e : {e : E // e ≠ e₀} => head e.1) C v := by
    intro C v; unfold degPar lift; rw [Finset.sum_map]; rfl
  refine ⟨insert e₀ (lift C₁), lift C₂, ?_, ?_, ?_⟩
  · intro v
    have hnot : e₀ ∉ lift C₁ := by
      simp only [lift, Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
      intro x _ hx; exact x.2 hx
    rw [Finset.insert_eq, degPar_union_disjoint tail head (Finset.disjoint_singleton_left.mpr hnot),
      hpar, hE₁ v, add_zero]
    simp [degPar, inc_loop tail head hloop]
  · intro v; rw [hpar]; exact hE₂ v
  · ext e
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coe_subtype, Finset.mem_univ, iff_true, lift]
    by_cases he : e = e₀
    · exact Or.inl (Or.inl he)
    · have hmem : (⟨e, he⟩ : {e : E // e ≠ e₀}) ∈ C₁ ∪ C₂ := hU ▸ Finset.mem_univ _
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Or.inl (Or.inr ⟨⟨e, he⟩, h1, rfl⟩)
      · exact Or.inr ⟨⟨e, he⟩, h2, rfl⟩

-- Reduction 2: parallel edges contraction
private lemma reduce_parallel {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) {u v : V} (huv : u ≠ v) {e₁ e₂ : E} (he12 : e₁ ≠ e₂)
    (h1 : (tail e₁ = u ∧ head e₁ = v) ∨ (tail e₁ = v ∧ head e₁ = u))
    (h2 : (tail e₂ = u ∧ head e₂ = v) ∨ (tail e₂ = v ∧ head e₂ = u))
    (hcov : TwoEulerianCover
      (fun e : {e : E // e ∉ ({e₁, e₂} : Finset E)} =>
        (if h : tail e.1 = v then (⟨u, huv⟩ : {x : V // x ≠ v}) else ⟨tail e.1, h⟩))
      (fun e : {e : E // e ∉ ({e₁, e₂} : Finset E)} =>
        (if h : head e.1 = v then (⟨u, huv⟩ : {x : V // x ≠ v}) else ⟨head e.1, h⟩))) :
    TwoEulerianCover tail head := by
  let D : Finset E := {e₁, e₂}
  let φ : V → {x : V // x ≠ v} := fun x => if h : x = v then ⟨u, huv⟩ else ⟨x, h⟩
  obtain ⟨C₁, C₂, hE₁, hE₂, hU⟩ := hcov
  let L (C : Finset {e : E // e ∉ D}) : Finset E := C.map (Function.Embedding.subtype _)
  have hfib_u : Finset.univ.filter (fun x : V => φ x = ⟨u, huv⟩) = {u, v} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, φ]
    by_cases hxv : x = v
    · simp [hxv]
    · simp [hxv, Subtype.mk.injEq]
  have hfib_other : ∀ (x : V), x ≠ u → ∀ (hxv : x ≠ v),
      Finset.univ.filter (fun y : V => φ y = ⟨x, hxv⟩) = {x} := by
    intro x hxu hxv
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, φ]
    by_cases hyv : y = v
    · simp [hyv, hxu.symm, hxv.symm]
    · simp [hyv, Subtype.mk.injEq]
  have hsum_uv : ∀ C, IsEvenSet (fun e : {e : E // e ∉ D} => φ (tail e.1))
      (fun e : {e : E // e ∉ D} => φ (head e.1)) C →
      degPar tail head (L C) u = degPar tail head (L C) v := by
    intro C hEC
    have h0 := hEC ⟨u, huv⟩
    rw [degPar_contract_eq tail head D _ φ C ⟨u, huv⟩, hfib_u, Finset.sum_pair huv] at h0
    calc degPar tail head (L C) u
        = degPar tail head (L C) u + (degPar tail head (L C) v + degPar tail head (L C) v) := by
          rw [zmod2_add_self, add_zero]
      _ = (degPar tail head (L C) u + degPar tail head (L C) v) + degPar tail head (L C) v := by
          rw [add_assoc]
      _ = degPar tail head (L C) v := by rw [h0, zero_add]
  have hother_zero : ∀ C, IsEvenSet (fun e : {e : E // e ∉ D} => φ (tail e.1))
      (fun e : {e : E // e ∉ D} => φ (head e.1)) C →
      ∀ x, x ≠ u → x ≠ v → degPar tail head (L C) x = 0 := by
    intro C hEC x hxu hxv
    have h0 := hEC ⟨x, hxv⟩
    rw [degPar_contract_eq tail head D _ φ C ⟨x, hxv⟩, hfib_other x hxu hxv,
      Finset.sum_singleton] at h0
    exact h0
  let p₁ := degPar tail head (L C₁) u
  let p₂ := degPar tail head (L C₂) u
  obtain ⟨hPU, hP₁, hP₂⟩ := parPick_spec p₁ p₂
  let emb : Fin 2 ↪ E := ⟨fun i => if i = 0 then e₁ else e₂, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
  let A₁ : Finset E := (parPick p₁ p₂).1.map emb
  let A₂ : Finset E := (parPick p₁ p₂).2.map emb
  have hdisj : ∀ (C : Finset {e : E // e ∉ D}) (S : Finset (Fin 2)), Disjoint (L C) (S.map emb) := by
    intro C S
    rw [Finset.disjoint_left]
    intro e heL heS
    obtain ⟨⟨e', he'⟩, _, rfl⟩ := Finset.mem_map.mp heL
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp heS
    apply he'
    fin_cases i
    · simp only [emb, Function.Embedding.coeFn_mk, Function.Embedding.coe_subtype, ↓reduceIte] at hi
      rw [← hi]; exact Finset.mem_insert_self _ _
    · simp only [emb, Function.Embedding.coeFn_mk, Function.Embedding.coe_subtype, Fin.reduceEq, ↓reduceIte] at hi
      rw [← hi]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hinc_e : ∀ (i : Fin 2) (x : V), inc tail head (emb i) x =
      if x = u ∨ x = v then 1 else 0 := by
    intro i x
    fin_cases i
    · change inc tail head e₁ x = _
      unfold inc
      rcases h1 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh] <;>
        simp only [@eq_comm _ u x, @eq_comm _ v x] <;>
        by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp [hxu, hxv, huv, huv.symm]
    · change inc tail head e₂ x = _
      unfold inc
      rcases h2 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh] <;>
        simp only [@eq_comm _ u x, @eq_comm _ v x] <;>
        by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp [hxu, hxv, huv, huv.symm]
  have hdegA : ∀ (S : Finset (Fin 2)) (x : V),
      degPar tail head (S.map emb) x = if x = u ∨ x = v then parPar S else 0 := by
    intro S x
    unfold degPar parPar
    rw [Finset.sum_map]
    simp only [hinc_e]
    by_cases hxv : x = u ∨ x = v
    · simp only [hxv, ↓reduceIte]
      have : ∑ i ∈ S, (1 : ZMod 2) = ∑ i : Fin 2, if i ∈ S then (1 : ZMod 2) else 0 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext i; simp) (fun _ _ => rfl)
      rw [this, Fin.sum_univ_two]
    · simp [hxv]
  refine ⟨L C₁ ∪ A₁, L C₂ ∪ A₂, ?_, ?_, ?_⟩
  · intro x
    rw [degPar_union_disjoint tail head (hdisj C₁ _), hdegA]
    by_cases hxu : x = u
    · subst hxu; simp [hP₁, p₁, zmod2_add_self]
    · by_cases hxv : x = v
      · subst hxv; simp [hP₁, ← hsum_uv C₁ hE₁, p₁, zmod2_add_self]
      · simp [hxu, hxv, hother_zero C₁ hE₁ x hxu hxv]
  · intro x
    rw [degPar_union_disjoint tail head (hdisj C₂ _), hdegA]
    by_cases hxu : x = u
    · subst hxu; simp [hP₂, p₂, zmod2_add_self]
    · by_cases hxv : x = v
      · subst hxv; simp [hP₂, ← hsum_uv C₂ hE₂, p₂, zmod2_add_self]
      · simp [hxu, hxv, hother_zero C₂ hE₂ x hxu hxv]
  · ext e
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases heD : e ∈ D
    · have hex : ∃ i : Fin 2, emb i = e := by
        rcases Finset.mem_insert.mp heD with rfl | hm
        · exact ⟨0, rfl⟩
        · exact ⟨1, (Finset.mem_singleton.mp hm).symm⟩
      obtain ⟨i, rfl⟩ := hex
      have hi : i ∈ (parPick p₁ p₂).1 ∪ (parPick p₁ p₂).2 := hPU ▸ Finset.mem_univ i
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · exact Or.inl (Or.inr (Finset.mem_map.mpr ⟨i, hi1, rfl⟩))
      · exact Or.inr (Or.inr (Finset.mem_map.mpr ⟨i, hi2, rfl⟩))
    · have hmem : (⟨e, heD⟩ : {e : E // e ∉ D}) ∈ C₁ ∪ C₂ := hU ▸ Finset.mem_univ _
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Or.inl (Or.inl (Finset.mem_map.mpr ⟨⟨e, heD⟩, h1, rfl⟩))
      · exact Or.inr (Or.inl (Finset.mem_map.mpr ⟨⟨e, heD⟩, h2, rfl⟩))

-- Reduction 3: degree-0 vertex deletion
private lemma reduce_deg0 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) {v : V} (hv : ∀ e : E, tail e ≠ v ∧ head e ≠ v)
    (hcov : TwoEulerianCover (fun e : E => (⟨tail e, (hv e).1⟩ : {x : V // x ≠ v}))
      (fun e : E => (⟨head e, (hv e).2⟩ : {x : V // x ≠ v}))) :
    TwoEulerianCover tail head := by
  obtain ⟨C₁, C₂, hE₁, hE₂, hU⟩ := hcov
  have hpar : ∀ C (x : V), degPar tail head C x =
      if h : x = v then 0 else
        degPar (fun e : E => (⟨tail e, (hv e).1⟩ : {x : V // x ≠ v}))
          (fun e : E => (⟨head e, (hv e).2⟩ : {x : V // x ≠ v})) C ⟨x, h⟩ := by
    intro C x
    by_cases hxv : x = v
    · subst hxv
      simp only [↓reduceDIte, degPar]
      apply Finset.sum_eq_zero
      intro e _
      simp [inc, (hv e).1, (hv e).2]
    · simp only [hxv, ↓reduceDIte, degPar, inc, Subtype.mk.injEq]
  exact ⟨C₁, C₂, fun x => by rw [hpar]; split_ifs; rfl; exact hE₁ _,
    fun x => by rw [hpar]; split_ifs; rfl; exact hE₂ _, hU⟩

-- Reduction 4: degree-2 vertex suppression
private lemma bridgeless_suppress_deg2 {V E : Type} [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (hbr : Bridgeless tail head)
    {v u w : V} (hvu : u ≠ v) (hvw : w ≠ v)
    {e₁ e₂ : E} (he12 : e₁ ≠ e₂)
    (h1 : (tail e₁ = u ∧ head e₁ = v) ∨ (tail e₁ = v ∧ head e₁ = u))
    (h2 : (tail e₂ = w ∧ head e₂ = v) ∨ (tail e₂ = v ∧ head e₂ = w))
    (honly : ∀ e : E, tail e = v ∨ head e = v → e = e₁ ∨ e = e₂) :
    let D : Finset E := {e₁, e₂}
    let V' := {x : V // x ≠ v}
    let E' := Option {e : E // e ∉ D}
    let tail' : E' → V' := fun oe => match oe with
      | none => ⟨u, hvu⟩
      | some ⟨e, he⟩ => ⟨tail e, fun h => he (by
          rcases honly e (Or.inl h) with rfl | rfl <;> simp [D])⟩
    let head' : E' → V' := fun oe => match oe with
      | none => ⟨w, hvw⟩
      | some ⟨e, he⟩ => ⟨head e, fun h => he (by
          rcases honly e (Or.inr h) with rfl | rfl <;> simp [D])⟩
    Bridgeless tail' head' := by
  intro D V' E' tail' head' oe
  let φ : V → V' := fun x => if h : x = v then ⟨u, hvu⟩ else ⟨x, h⟩
  cases oe with
  | some e =>
    rcases e with ⟨e, he⟩
    have hte_ne : tail e ≠ v := fun h => he (by rcases honly e (Or.inl h) with rfl | rfl <;> simp [D])
    have hhe_ne : head e ≠ v := fun h => he (by rcases honly e (Or.inr h) with rfl | rfl <;> simp [D])
    have hφt : φ (tail e) = tail' (some ⟨e, he⟩) := by simp [φ, tail', hte_ne]
    have hφh : φ (head e) = head' (some ⟨e, he⟩) := by simp [φ, head', hhe_ne]
    rw [← hφt, ← hφh]
    have hgen : ∀ a b, Relation.ReflTransGen (AdjWithout tail head e) a b →
        Relation.ReflTransGen (AdjWithout tail' head' (some ⟨e, he⟩)) (φ a) (φ b) := by
      intro a b hreach
      induction hreach with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        obtain ⟨e', he'_ne, hdir⟩ := hstep
        by_cases he'1 : e' = e₁
        · subst he'1
          have hφbc : φ b = φ c := by
            rcases h1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;>
              rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [φ, ht1, hh1, hvu]
          rwa [← hφbc]
        · by_cases he'2 : e' = e₂
          · subst he'2
            apply Relation.ReflTransGen.tail ih
            refine ⟨none, by simp, ?_⟩
            rcases h2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ <;>
              rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [φ, tail', head', ht2, hh2, hvw]
          · have he'D : e' ∉ D := by simp [D, he'1, he'2]
            have htb : tail e' ≠ v := fun h => he'D (by rcases honly e' (Or.inl h) with rfl | rfl <;> simp [D])
            have hhb : head e' ≠ v := fun h => he'D (by rcases honly e' (Or.inr h) with rfl | rfl <;> simp [D])
            apply Relation.ReflTransGen.tail ih
            refine ⟨some ⟨e', he'D⟩, fun h => he'_ne (by injection h with h'; exact congrArg Subtype.val h'), ?_⟩
            rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨by simp [φ, tail', htb], by simp [φ, head', hhb]⟩
            · exact Or.inr ⟨by simp [φ, tail', htb], by simp [φ, head', hhb]⟩
    exact hgen _ _ (hbr e)
  | none =>
    have hvu_walk : Relation.ReflTransGen (AdjWithout tail head e₁) v u := by
      have hreach := hbr e₁
      rcases h1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩
      · rw [ht1, hh1] at hreach
        have hsym : ∀ {x y}, Relation.ReflTransGen (AdjWithout tail head e₁) x y →
            Relation.ReflTransGen (AdjWithout tail head e₁) y x := by
          intro x y hr
          induction hr with
          | refl => exact Relation.ReflTransGen.refl
          | @tail a b _ hst ih =>
            obtain ⟨e', hne', hd⟩ := hst
            exact Relation.ReflTransGen.head ⟨e', hne', hd.symm⟩ ih
        exact hsym hreach
      · rw [ht1, hh1] at hreach; exact hreach
    have hinv : ∀ x : V, Relation.ReflTransGen (AdjWithout tail head e₁) x u →
        (x = v → Relation.ReflTransGen (AdjWithout tail' head' none) ⟨w, hvw⟩ ⟨u, hvu⟩) ∧
        (∀ hx : x ≠ v, Relation.ReflTransGen (AdjWithout tail' head' none) ⟨x, hx⟩ ⟨u, hvu⟩) := by
      intro x hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact ⟨fun h => (hvu h).elim, fun _ => Relation.ReflTransGen.refl⟩
      | @head a b hab _ ih =>
        obtain ⟨e', he'1, hdir⟩ := hab
        constructor
        · intro hav
          subst a
          have he'2 : e' = e₂ := by
            have hor : tail e' = v ∨ head e' = v := by
              rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
            exact (honly e' hor).resolve_left he'1
          subst he'2
          have hbw : b = w := by
            rcases h2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ <;>
              rcases hdir with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
              simp_all
          subst hbw
          exact ih.2 hvw
        · intro hav
          by_cases hbv : b = v
          · subst b
            have he'2 : e' = e₂ := by
              have hor : tail e' = v ∨ head e' = v := by
                rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩
                · exact Or.inr rfl
                · exact Or.inl rfl
              exact (honly e' hor).resolve_left he'1
            subst he'2
            have haw : a = w := by
              rcases h2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ <;>
                rcases hdir with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
                simp_all
            subst haw
            exact ih.1 rfl
          · have he'2 : e' ≠ e₂ := by
              intro h
              subst h
              rcases h2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ <;>
                rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                simp_all
            have he'D : e' ∉ D := by simp [D, he'1, he'2]
            have hstep' : AdjWithout tail' head' none ⟨a, hav⟩ ⟨b, hbv⟩ := by
              refine ⟨some ⟨e', he'D⟩, by simp, ?_⟩
              rcases hdir with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩
              · exact Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩
            exact Relation.ReflTransGen.head hstep' (ih.2 hbv)
    have hwu := (hinv v hvu_walk).1 rfl
    have hsym' : ∀ {x y}, Relation.ReflTransGen (AdjWithout tail' head' none) x y →
        Relation.ReflTransGen (AdjWithout tail' head' none) y x := by
      intro x y hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hst ih =>
        obtain ⟨e', hne', hd⟩ := hst
        exact Relation.ReflTransGen.head ⟨e', hne', hd.symm⟩ ih
    exact hsym' hwu

private lemma reduce_deg2 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V)
    {v u w : V} (hvu : u ≠ v) (hvw : w ≠ v)
    {e₁ e₂ : E} (he12 : e₁ ≠ e₂)
    (h1 : (tail e₁ = u ∧ head e₁ = v) ∨ (tail e₁ = v ∧ head e₁ = u))
    (h2 : (tail e₂ = w ∧ head e₂ = v) ∨ (tail e₂ = v ∧ head e₂ = w))
    (honly : ∀ e : E, tail e = v ∨ head e = v → e = e₁ ∨ e = e₂)
    (hcov :
      let D : Finset E := {e₁, e₂}
      let V' := {x : V // x ≠ v}
      let E' := Option {e : E // e ∉ D}
      let tail' : E' → V' := fun oe => match oe with
        | none => ⟨u, hvu⟩
        | some ⟨e, he⟩ => ⟨tail e, fun h => he (by
            rcases honly e (Or.inl h) with rfl | rfl <;> simp [D])⟩
      let head' : E' → V' := fun oe => match oe with
        | none => ⟨w, hvw⟩
        | some ⟨e, he⟩ => ⟨head e, fun h => he (by
            rcases honly e (Or.inr h) with rfl | rfl <;> simp [D])⟩
      TwoEulerianCover tail' head') :
    TwoEulerianCover tail head := by
  let D : Finset E := {e₁, e₂}
  let V' := {x : V // x ≠ v}
  let E' := Option {e : E // e ∉ D}
  let tail' : E' → V' := fun oe => match oe with
    | none => ⟨u, hvu⟩
    | some ⟨e, he⟩ => ⟨tail e, fun h => he (by
        rcases honly e (Or.inl h) with rfl | rfl <;> simp [D])⟩
  let head' : E' → V' := fun oe => match oe with
    | none => ⟨w, hvw⟩
    | some ⟨e, he⟩ => ⟨head e, fun h => he (by
        rcases honly e (Or.inr h) with rfl | rfl <;> simp [D])⟩
  obtain ⟨C₁, C₂, hE₁, hE₂, hU⟩ := hcov
  let lift (C : Finset E') : Finset E :=
    Finset.univ.filter (fun e =>
      if h : e ∈ D then none ∈ C else some ⟨e, h⟩ ∈ C)
  have hlift_even : ∀ C, IsEvenSet tail' head' C → IsEvenSet tail head (lift C) := by
    intro C hEC x
    have hinc12 : inc tail head e₁ x + inc tail head e₂ x =
        if x = v then 0 else
          (if w = x then 1 else 0) + (if u = x then 1 else 0) := by
      unfold inc
      rcases h1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases h2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ <;>
        rw [ht1, hh1, ht2, hh2]
      all_goals
        simp only [@eq_comm _ u x, @eq_comm _ v x, @eq_comm _ w x]
        by_cases hxv : x = v
        · subst x; simp [hvu.symm, hvw.symm, zmod2_add_self]
        · by_cases hxu : x = u
          · subst x; by_cases hxw : u = w
            · subst hxw; simp [hxv, zmod2_add_self]
            · simp [hxv, hxw]
          · by_cases hxw : x = w
            · subst x; simp [hxv, hxu]
            · simp [hxv, hxu, hxw]
    have hsplit : lift C = (lift C ∩ D) ∪ (lift C \ D) := by ext e; simp; tauto
    have hdisj : Disjoint (lift C ∩ D) (lift C \ D) :=
      Finset.disjoint_left.mpr (fun e h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
    rw [hsplit, degPar_union_disjoint tail head hdisj]
    have hD_part : degPar tail head (lift C ∩ D) x =
        if none ∈ C then inc tail head e₁ x + inc tail head e₂ x else 0 := by
      by_cases hnone : none ∈ C
      · have heq : lift C ∩ D = {e₁, e₂} := by
          ext e
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, lift, D]
          constructor
          · intro h; exact h.2
          · intro h; exact ⟨by simp [h, hnone], h⟩
        rw [if_pos hnone, heq, degPar, Finset.sum_pair he12]
      · have heq : lift C ∩ D = ∅ := by
          ext e
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, lift]
          rintro ⟨h1', h2'⟩
          simp [h2', hnone] at h1'
        rw [if_neg hnone, heq]; simp [degPar]
    have hrest_part : degPar tail head (lift C \ D) x =
        if hx : x = v then 0 else
          degPar tail' head' (C.erase none) ⟨x, hx⟩ := by
      by_cases hx : x = v
      · subst x
        rw [dif_pos rfl]
        unfold degPar
        apply Finset.sum_eq_zero
        intro e he
        have heD : e ∉ D := (Finset.mem_sdiff.mp he).2
        have h1' : tail e ≠ v := fun h => heD (by rcases honly e (Or.inl h) with rfl | rfl <;> simp [D])
        have h2' : head e ≠ v := fun h => heD (by rcases honly e (Or.inr h) with rfl | rfl <;> simp [D])
        simp [inc, h1', h2']
      · rw [dif_neg hx]
        unfold degPar
        refine Finset.sum_bij (fun e he => some ⟨e, (Finset.mem_sdiff.mp he).2⟩) ?_ ?_ ?_ ?_
        · intro e he
          have heD : e ∉ D := (Finset.mem_sdiff.mp he).2
          have heL := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
          simp only [heD, ↓reduceDIte] at heL
          exact Finset.mem_erase.mpr ⟨by simp, heL⟩
        · intro a _ b _ hab
          injection hab with h'
          exact congrArg Subtype.val h'
        · intro oe hoe
          rcases Finset.mem_erase.mp hoe with ⟨hne, hoC⟩
          cases oe with
          | none => exact (hne rfl).elim
          | some e =>
            refine ⟨e.1, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.2⟩, rfl⟩
            simp [e.2, hoC]
        · intro e _
          unfold inc
          have h1e : head' (some ⟨e, (Finset.mem_sdiff.mp ‹_›).2⟩) = ⟨x, hx⟩ ↔ head e = x :=
            Subtype.ext_iff
          have h2e : tail' (some ⟨e, (Finset.mem_sdiff.mp ‹_›).2⟩) = ⟨x, hx⟩ ↔ tail e = x :=
            Subtype.ext_iff
          rw [if_congr h1e rfl rfl, if_congr h2e rfl rfl]
    rw [hD_part, hrest_part, hinc12]
    by_cases hx : x = v
    · simp [hx]
    · rw [dif_neg hx, if_neg hx]
      have h0 := hEC ⟨x, hx⟩
      by_cases hnone : none ∈ C
      · rw [if_pos hnone, degPar_erase tail' head' hnone, h0, zero_add]
        have h1n : head' none = ⟨x, hx⟩ ↔ w = x := Subtype.ext_iff
        have h2n : tail' none = ⟨x, hx⟩ ↔ u = x := Subtype.ext_iff
        unfold inc
        rw [if_congr h1n rfl rfl, if_congr h2n rfl rfl]
        exact zmod2_add_self _
      · rw [if_neg hnone, zero_add, Finset.erase_eq_of_notMem hnone, h0]
  refine ⟨lift C₁, lift C₂, hlift_even C₁ hE₁, hlift_even C₂ hE₂, ?_⟩
  ext e
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, lift]
  by_cases heD : e ∈ D
  · simp only [heD, ↓reduceDIte]
    have : (none : E') ∈ C₁ ∪ C₂ := hU ▸ Finset.mem_univ none
    exact Finset.mem_union.mp this
  · simp only [heD, ↓reduceDIte]
    have : (some ⟨e, heD⟩ : E') ∈ C₁ ∪ C₂ := hU ▸ Finset.mem_univ _
    exact Finset.mem_union.mp this

-- Reduction 5: triangle contraction
private lemma reduce_triangle {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {e₁ e₂ e₃ : E} (he12 : e₁ ≠ e₂) (he23 : e₂ ≠ e₃) (he13 : e₁ ≠ e₃)
    (h1 : (tail e₁ = a ∧ head e₁ = b) ∨ (tail e₁ = b ∧ head e₁ = a))
    (h2 : (tail e₂ = b ∧ head e₂ = c) ∨ (tail e₂ = c ∧ head e₂ = b))
    (h3 : (tail e₃ = c ∧ head e₃ = a) ∨ (tail e₃ = a ∧ head e₃ = c))
    (hcov :
      let D : Finset E := {e₁, e₂, e₃}
      let V' := {x : V // x ≠ b ∧ x ≠ c}
      let φ : V → V' := fun x => if h : x ≠ b ∧ x ≠ c then ⟨x, h⟩ else ⟨a, ⟨hab, hac⟩⟩
      TwoEulerianCover
        (fun e : {e : E // e ∉ D} => φ (tail e.1))
        (fun e : {e : E // e ∉ D} => φ (head e.1))) :
    TwoEulerianCover tail head := by
  let D : Finset E := {e₁, e₂, e₃}
  let V' := {x : V // x ≠ b ∧ x ≠ c}
  let φ : V → V' := fun x => if h : x ≠ b ∧ x ≠ c then ⟨x, h⟩ else ⟨a, ⟨hab, hac⟩⟩
  obtain ⟨C₁, C₂, hE₁, hE₂, hU⟩ := hcov
  let L (C : Finset {e : E // e ∉ D}) : Finset E := C.map (Function.Embedding.subtype _)
  have hfib_a : Finset.univ.filter (fun x : V => φ x = ⟨a, ⟨hab, hac⟩⟩) = {a, b, c} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, φ]
    by_cases h : x ≠ b ∧ x ≠ c
    · rw [dif_pos h]; simp only [h.1, h.2, or_false]; exact Subtype.ext_iff
    · simp only [h, ↓reduceDIte, true_iff]
      by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · right; right; by_contra hxc; exact h ⟨hxb, hxc⟩
  have hfib_other : ∀ (x : V), x ≠ a → ∀ (hxb : x ≠ b) (hxc : x ≠ c),
      Finset.univ.filter (fun y : V => φ y = ⟨x, ⟨hxb, hxc⟩⟩) = {x} := by
    intro x hxa hxb hxc
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, φ]
    by_cases h : y ≠ b ∧ y ≠ c
    · rw [dif_pos h]; exact Subtype.ext_iff
    · rw [dif_neg h]
      constructor
      · intro heq; exact (hxa (Subtype.mk.inj heq).symm).elim
      · intro hy; subst hy; exact (h ⟨hxb, hxc⟩).elim
  have hsum_abc : ∀ C, IsEvenSet (fun e : {e : E // e ∉ D} => φ (tail e.1))
      (fun e : {e : E // e ∉ D} => φ (head e.1)) C →
      degPar tail head (L C) a + degPar tail head (L C) b + degPar tail head (L C) c = 0 := by
    intro C hEC
    have h0 := hEC ⟨a, ⟨hab, hac⟩⟩
    rw [degPar_contract_eq tail head D V' φ C ⟨a, ⟨hab, hac⟩⟩, hfib_a] at h0
    have hsum3 : ∑ v ∈ ({a, b, c} : Finset V), degPar tail head (L C) v =
        degPar tail head (L C) a + degPar tail head (L C) b + degPar tail head (L C) c := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
    rw [hsum3] at h0
    exact h0
  have hother_zero : ∀ C, IsEvenSet (fun e : {e : E // e ∉ D} => φ (tail e.1))
      (fun e : {e : E // e ∉ D} => φ (head e.1)) C →
      ∀ x, x ≠ a → x ≠ b → x ≠ c → degPar tail head (L C) x = 0 := by
    intro C hEC x hxa hxb hxc
    have h0 := hEC ⟨x, ⟨hxb, hxc⟩⟩
    rw [degPar_contract_eq tail head D V' φ C ⟨x, ⟨hxb, hxc⟩⟩, hfib_other x hxa hxb hxc,
      Finset.sum_singleton] at h0
    exact h0
  let pa₁ := degPar tail head (L C₁) a
  let pb₁ := degPar tail head (L C₁) b
  let pc₁ := degPar tail head (L C₁) c
  let pa₂ := degPar tail head (L C₂) a
  let pb₂ := degPar tail head (L C₂) b
  let pc₂ := degPar tail head (L C₂) c
  obtain ⟨hTU, hT₁, hT₂⟩ := triPick_spec pa₁ pb₁ pc₁ pa₂ pb₂ pc₂
    (hsum_abc C₁ hE₁) (hsum_abc C₂ hE₂)
  let emb : Fin 3 ↪ E := ⟨fun i => if i = 0 then e₁ else if i = 1 then e₂ else e₃, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
  let A₁ : Finset E := (triPick pa₁ pb₁ pc₁ pa₂ pb₂ pc₂).1.map emb
  let A₂ : Finset E := (triPick pa₁ pb₁ pc₁ pa₂ pb₂ pc₂).2.map emb
  have hdisj : ∀ (C : Finset {e : E // e ∉ D}) (S : Finset (Fin 3)), Disjoint (L C) (S.map emb) := by
    intro C S
    rw [Finset.disjoint_left]
    intro e heL heS
    obtain ⟨⟨e', he'⟩, _, rfl⟩ := Finset.mem_map.mp heL
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp heS
    apply he'
    fin_cases i
    · change (if (0 : Fin 3) = 0 then e₁ else if (0 : Fin 3) = 1 then e₂ else e₃) = e' at hi
      simp only [↓reduceIte] at hi
      rw [← hi]; simp [D]
    · change (if (1 : Fin 3) = 0 then e₁ else if (1 : Fin 3) = 1 then e₂ else e₃) = e' at hi
      simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hi
      rw [← hi]; simp [D]
    · change (if (2 : Fin 3) = 0 then e₁ else if (2 : Fin 3) = 1 then e₂ else e₃) = e' at hi
      simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at hi
      rw [← hi]; simp [D]
  have hdegA : ∀ (S : Finset (Fin 3)) (x : V),
      degPar tail head (S.map emb) x =
        if x = a then (triPar S).1
        else if x = b then (triPar S).2.1
        else if x = c then (triPar S).2.2
        else 0 := by
    intro S x
    unfold degPar triPar
    rw [Finset.sum_map]
    have hsum : ∑ i ∈ S, inc tail head (emb i) x =
        ∑ i : Fin 3, if i ∈ S then inc tail head (emb i) x else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext i; simp) (fun _ _ => rfl)
    rw [hsum, Fin.sum_univ_three]
    have hi0 : inc tail head (emb 0) x = if x = a ∨ x = b then 1 else 0 := by
      change inc tail head e₁ x = _; unfold inc
      rcases h1 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh] <;>
        simp only [@eq_comm _ a x, @eq_comm _ b x] <;>
        by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp [hxa, hxb, hab, hab.symm]
    have hi1 : inc tail head (emb 1) x = if x = b ∨ x = c then 1 else 0 := by
      change inc tail head e₂ x = _; unfold inc
      rcases h2 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh] <;>
        simp only [@eq_comm _ b x, @eq_comm _ c x] <;>
        by_cases hxb : x = b <;> by_cases hxc : x = c <;> simp [hxb, hxc, hbc, hbc.symm]
    have hi2 : inc tail head (emb 2) x = if x = c ∨ x = a then 1 else 0 := by
      change inc tail head e₃ x = _; unfold inc
      rcases h3 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh] <;>
        simp only [@eq_comm _ c x, @eq_comm _ a x] <;>
        by_cases hxc : x = c <;> by_cases hxa : x = a <;> simp [hxc, hxa, hac, hac.symm]
    rw [hi0, hi1, hi2]
    by_cases hxa : x = a
    · subst hxa; simp [hab, hac, hab.symm, hac.symm]
    · by_cases hxb : x = b
      · subst hxb; simp [hab, hbc, hab.symm, hbc.symm]
      · by_cases hxc : x = c
        · subst hxc; simp [hac, hbc, hac.symm, hbc.symm]
        · simp [hxa, hxb, hxc]
  refine ⟨L C₁ ∪ A₁, L C₂ ∪ A₂, ?_, ?_, ?_⟩
  · intro x
    rw [degPar_union_disjoint tail head (hdisj C₁ _), hdegA, hT₁]
    by_cases hxa : x = a
    · subst hxa; simp [pa₁, zmod2_add_self]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa, pb₁, zmod2_add_self]
      · by_cases hxc : x = c
        · subst hxc; simp [hxa, hxb, pc₁, zmod2_add_self]
        · simp [hxa, hxb, hxc, hother_zero C₁ hE₁ x hxa hxb hxc]
  · intro x
    rw [degPar_union_disjoint tail head (hdisj C₂ _), hdegA, hT₂]
    by_cases hxa : x = a
    · subst hxa; simp [pa₂, zmod2_add_self]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa, pb₂, zmod2_add_self]
      · by_cases hxc : x = c
        · subst hxc; simp [hxa, hxb, pc₂, zmod2_add_self]
        · simp [hxa, hxb, hxc, hother_zero C₂ hE₂ x hxa hxb hxc]
  · ext e
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases heD : e ∈ D
    · have hex : ∃ i : Fin 3, emb i = e := by
        rcases Finset.mem_insert.mp heD with rfl | hm
        · exact ⟨0, rfl⟩
        · rcases Finset.mem_insert.mp hm with rfl | hm2
          · exact ⟨1, rfl⟩
          · exact ⟨2, (Finset.mem_singleton.mp hm2).symm⟩
      obtain ⟨i, rfl⟩ := hex
      have hi : i ∈ (triPick pa₁ pb₁ pc₁ pa₂ pb₂ pc₂).1 ∪ (triPick pa₁ pb₁ pc₁ pa₂ pb₂ pc₂).2 :=
        hTU ▸ Finset.mem_univ i
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · exact Or.inl (Or.inr (Finset.mem_map.mpr ⟨i, hi1, rfl⟩))
      · exact Or.inr (Or.inr (Finset.mem_map.mpr ⟨i, hi2, rfl⟩))
    · have hmem : (⟨e, heD⟩ : {e : E // e ∉ D}) ∈ C₁ ∪ C₂ := hU ▸ Finset.mem_univ _
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Or.inl (Or.inl (Finset.mem_map.mpr ⟨⟨e, heD⟩, h1, rfl⟩))
      · exact Or.inr (Or.inl (Finset.mem_map.mpr ⟨⟨e, heD⟩, h2, rfl⟩))

end Layer3

/-!
## Layer 4: Simple triangle-free graphs with delta >= 3 and |V| <= 9 are supereulerian
-/

section Layer4

private lemma card_filter_eq_dec {α : Type*} [Fintype α] {p : α → Prop}
    {d₁ d₂ : DecidablePred p} :
    (@Finset.filter α p d₁ Finset.univ).card = (@Finset.filter α p d₂ Finset.univ).card := by
  congr 1; ext x; simp

private lemma card_filter_comap {n : ℕ} (G : SimpleGraph (Fin n)) (ρ : Fin n ≃ Fin n)
    (v : Fin n) {d₁ : DecidablePred ((G.comap ρ).Adj v)} {d₂ : DecidablePred (G.Adj (ρ v))} :
    (@Finset.filter _ ((G.comap ρ).Adj v) d₁ Finset.univ).card =
    (@Finset.filter _ (G.Adj (ρ v)) d₂ Finset.univ).card := by
  refine Finset.card_bij (fun u _ => ρ u)
    (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
    (fun a _ b _ hab => ρ.injective hab)
    (fun w hw => ⟨ρ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [SimpleGraph.comap] using (Finset.mem_filter.mp hw).2⟩, ρ.apply_symm_apply w⟩)

private lemma ite_one_zero_toNat (P : Prop) {d : Decidable P} :
    @ite ℕ P d 1 0 = (@decide P (Classical.propDecidable P)).toNat := by
  by_cases h : P <;> simp [h]

private lemma getD_mem_of_lt {α : Type*} (l : List α) (k : ℕ) (a : α) (h : k < l.length) :
    l.getD k a ∈ l := by
  induction l generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    cases k with
    | zero => simp [List.getD]
    | succ k' =>
      simp only [List.getD_cons_succ]
      exact List.mem_cons_of_mem x (ih k' (by simp at h; omega))

private lemma pairwise_of_noDupEdges {n : ℕ} (edges : List (Fin n × Fin n))
    (h : noDupEdges edges = true) :
    edges.Pairwise (fun p q => pairEq p q = false) := by
  induction edges with
  | nil => exact List.Pairwise.nil
  | cons p rest ih =>
    simp only [noDupEdges, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    exact List.pairwise_cons.mpr ⟨fun q hq => by
      have := h.1 q hq
      cases hpq : pairEq p q <;> simp_all, ih h.2⟩

private lemma nodup_otherEnd_of_noDupEdges {n : ℕ} (edges : List (Fin n × Fin n))
    (hnd : noDupEdges edges = true) (hnl : ∀ p ∈ edges, p.1 ≠ p.2) (v : Fin n) :
    ((edges.filter (fun p => p.1 == v || p.2 == v)).map (fun p => if p.1 = v then p.2 else p.1)).Nodup := by
  have hpw : (edges.filter (fun p => p.1 == v || p.2 == v)).Pairwise (fun p q => pairEq p q = false) :=
    (pairwise_of_noDupEdges edges hnd).filter _
  rw [List.Nodup, List.pairwise_map]
  exact hpw.imp_of_mem (by
    intro p q hp hq hpq heq
    have hp' := List.mem_filter.mp hp
    have hq' := List.mem_filter.mp hq
    simp only [Bool.or_eq_true, beq_iff_eq] at hp' hq'
    have hpne := hnl p hp'.1
    have hqne := hnl q hq'.1
    unfold pairEq at hpq
    rcases hp'.2 with hp1 | hp2 <;> rcases hq'.2 with hq1 | hq2
    · simp only [hp1, hq1, ↓reduceIte] at heq
      simp [hp1, hq1, heq] at hpq
    · have hq1' : q.1 ≠ v := fun h => hqne (h.trans hq2.symm)
      simp only [hp1, hq1', ↓reduceIte] at heq
      simp [hp1, hq2, heq] at hpq
    · have hp1' : p.1 ≠ v := fun h => hpne (h.trans hp2.symm)
      simp only [hp1', hq1, ↓reduceIte] at heq
      simp [hp2, hq1, heq] at hpq
    · have hp1' : p.1 ≠ v := fun h => hpne (h.trans hp2.symm)
      have hq1' : q.1 ≠ v := fun h => hqne (h.trans hq2.symm)
      simp only [hp1', hq1', ↓reduceIte] at heq
      simp [hp2, hq2, heq] at hpq)

private def SimpleSupereulerian {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ H : SimpleGraph (Fin n), H ≤ G ∧
    (∀ v : Fin n, Even (Finset.univ.filter (H.Adj v)).card) ∧ H.Connected

private lemma supereulerian_of_checkEvenSpanning {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n))
    (edges : List (Fin n × Fin n))
    (hcheck : checkEvenSpanning hn (fun u v => decide (G.Adj u v)) edges = true) :
    SimpleSupereulerian G := by
  simp only [checkEvenSpanning, Bool.and_eq_true, List.all_eq_true,
    bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨hall, hnd⟩, heven⟩, hreach⟩
  let H : SimpleGraph (Fin n) :=
    { Adj := fun u v => ∃ p ∈ edges, (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)
      symm := ⟨fun _ _ ⟨p, hp, hor⟩ => ⟨p, hp, hor.symm⟩⟩
      loopless := ⟨fun _ ⟨p, hp, hor⟩ => by
        have hne := (hall p hp).1
        rcases hor with ⟨rfl, h2⟩ | ⟨h1, rfl⟩
        · exact hne h2.symm
        · exact hne h1⟩ }
  refine ⟨H, ?_, ?_, ?_⟩
  · intro u v ⟨p, hp, hor⟩
    have hadj := (hall p hp).2
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  · intro v
    let incL := edges.filter (fun p => p.1 == v || p.2 == v)
    let otherEnd (p : Fin n × Fin n) : Fin n := if p.1 = v then p.2 else p.1
    have hnodup : (incL.map otherEnd).Nodup :=
      nodup_otherEnd_of_noDupEdges edges hnd (fun p hp => (hall p hp).1) v
    have hset : (incL.map otherEnd).toFinset = Finset.univ.filter (H.Adj v) := by
      ext w
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Bool.or_eq_true,
        beq_iff_eq, Finset.mem_filter, Finset.mem_univ, true_and, incL, H]
      constructor
      · rintro ⟨p, ⟨hp, hor⟩, rfl⟩
        have hpne := (hall p hp).1
        refine ⟨p, hp, ?_⟩
        rcases hor with hp1 | hp2
        · exact Or.inl ⟨hp1, by simp [otherEnd, hp1]⟩
        · have hp1' : p.1 ≠ v := fun h => hpne (h.trans hp2.symm)
          exact Or.inr ⟨by simp [otherEnd, hp1'], hp2⟩
      · rintro ⟨p, hp, ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩⟩
        · exact ⟨p, ⟨hp, Or.inl hp1⟩, by dsimp [otherEnd]; rw [if_pos hp1, hp2]⟩
        · have hpne := (hall p hp).1
          have hp1' : p.1 ≠ v := fun h => hpne (h.trans hp2.symm)
          exact ⟨p, ⟨hp, Or.inr hp2⟩, by dsimp [otherEnd]; rw [if_neg hp1', hp1]⟩
    have hcard_eq : (Finset.univ.filter (H.Adj v)).card = incL.length := by
      rw [← hset, List.toFinset_card_of_nodup hnodup, List.length_map]
    have hmod := heven v (List.mem_finRange v)
    rw [List.countP_eq_length_filter] at hmod
    have hev_inc : Even incL.length := Nat.even_iff.mpr hmod
    exact (card_filter_eq_dec.trans hcard_eq).symm ▸ hev_inc
  · have hstep_ok : ∀ (vis : Fin n → Bool),
        (∀ x, vis x = true → H.Reachable ⟨0, hn⟩ x) →
        ∀ x, reachStep edges vis x = true → H.Reachable ⟨0, hn⟩ x := by
      intro vis hvis x hx
      simp only [reachStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq] at hx
      rcases hx with hv | ⟨p, hp, ⟨rfl, hv2⟩ | ⟨rfl, hv1⟩⟩
      · exact hvis x hv
      · exact (hvis p.2 hv2).trans (SimpleGraph.Adj.reachable ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩)
      · exact (hvis p.1 hv1).trans (SimpleGraph.Adj.reachable ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)
    have hreachN_ok : ∀ (k : ℕ) (vis : Fin n → Bool),
        (∀ x, vis x = true → H.Reachable ⟨0, hn⟩ x) →
        ∀ x, reachN edges k vis x = true → H.Reachable ⟨0, hn⟩ x := by
      intro k
      induction k with
      | zero => intro vis hvis x hx; exact hvis x hx
      | succ k ih => intro vis hvis x hx; exact ih _ (hstep_ok vis hvis) x hx
    have hall_reach : ∀ x : Fin n, H.Reachable ⟨0, hn⟩ x := by
      intro x
      apply hreachN_ok n (fun y => y == ⟨0, hn⟩) _ x (hreach x (List.mem_finRange x))
      intro y hy
      simp only [beq_iff_eq] at hy
      subst hy
      exact SimpleGraph.Reachable.refl _
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨fun u v => (hall_reach u).symm.trans (hall_reach v)⟩

private lemma simpleSupereulerian_of_equiv {n : ℕ} (G : SimpleGraph (Fin n))
    (σ : Fin n ≃ Fin n) (h : SimpleSupereulerian (G.comap σ)) :
    SimpleSupereulerian G := by
  obtain ⟨H, hle, hev, hconn⟩ := h
  refine ⟨H.comap σ.symm, ?_, ?_, ?_⟩
  · intro u v huv
    have := hle huv
    simpa [SimpleGraph.comap] using this
  · intro v
    exact (card_filter_comap H σ.symm v).symm ▸ hev (σ.symm v)
  · haveI : Nonempty (Fin n) := hconn.nonempty
    refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := hconn.preconnected (σ.symm u) (σ.symm v)
    have hmap : ∀ a b : Fin n, H.Walk a b → (H.comap σ.symm).Reachable (σ a) (σ b) := by
      intro a b w'
      induction w' with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        have hadj : (H.comap σ.symm).Adj (σ a) (σ b) := by
          simpa [SimpleGraph.comap] using hab
        exact hadj.reachable.trans ih
    simpa using hmap (σ.symm u) (σ.symm v) w

private lemma simpleSupereulerian_of_edgeMinimal {n : ℕ}
    (hEM : ∀ (G : SimpleGraph (Fin n)),
      (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) →
      (∀ v, 3 ≤ (Finset.univ.filter (G.Adj v)).card) →
      (∀ u v, G.Adj u v → (Finset.univ.filter (G.Adj u)).card = 3 ∨
        (Finset.univ.filter (G.Adj v)).card = 3) →
      SimpleSupereulerian G)
    (G : SimpleGraph (Fin n))
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hδ : ∀ v, 3 ≤ (Finset.univ.filter (G.Adj v)).card) :
    SimpleSupereulerian G := by
  induction hk : (Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card
      using Nat.strong_induction_on generalizing G with
  | _ k ih =>
    by_cases hem : ∀ u v, G.Adj u v → (Finset.univ.filter (G.Adj u)).card = 3 ∨
        (Finset.univ.filter (G.Adj v)).card = 3
    · exact hEM G htf hδ hem
    · push Not at hem
      obtain ⟨x, y, hxy, hdx, hdy⟩ := hem
      have hdx4 : 4 ≤ (Finset.univ.filter (G.Adj x)).card := by have := hδ x; omega
      have hdy4 : 4 ≤ (Finset.univ.filter (G.Adj y)).card := by have := hδ y; omega
      let G' : SimpleGraph (Fin n) :=
        { Adj := fun u v => G.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun hor => h2 (by tauto)⟩⟩
          loopless := ⟨fun _ ⟨h1, _⟩ => G.irrefl h1⟩ }
      have hle : G' ≤ G := fun _ _ h => h.1
      have htf' : ∀ a b c, G'.Adj a b → G'.Adj b c → ¬ G'.Adj a c :=
        fun a b c h1 h2 h3 => htf a b c h1.1 h2.1 h3.1
      have hδ' : ∀ v, 3 ≤ (Finset.univ.filter (G'.Adj v)).card := by
        intro v
        by_cases hvx : v = x
        · subst hvx
          have heq : Finset.univ.filter (G'.Adj v) = (Finset.univ.filter (G.Adj v)).erase y := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, G']
            have hne : v ≠ y := G.ne_of_adj hxy
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨fun hw => h2 (by simp [hw]), h1⟩
            · rintro ⟨hw, h1⟩; exact ⟨h1, by intro hor; simp [hw, hne] at hor⟩
          rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)]
          omega
        · by_cases hvy : v = y
          · subst hvy
            have heq : Finset.univ.filter (G'.Adj v) = (Finset.univ.filter (G.Adj v)).erase x := by
              ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, G']
              have hne : x ≠ v := G.ne_of_adj hxy
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨fun hw => h2 (by simp [hw]), h1⟩
              · rintro ⟨hw, h1⟩; exact ⟨h1, by intro hor; simp [hw, hne.symm] at hor⟩
            rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩)]
            omega
          · have heq : Finset.univ.filter (G'.Adj v) = Finset.univ.filter (G.Adj v) := by
              ext w; simp [G', hvx, hvy]
            rw [heq]; exact hδ v
      have hlt : (Finset.univ.filter (fun p : Fin n × Fin n => G'.Adj p.1 p.2)).card < k := by
        rw [← hk]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro p hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hle (Finset.mem_filter.mp hp).2⟩
        · intro heq
          have hmem := Finset.ext_iff.mp heq (x, y)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact (hmem.mpr hxy).2 (Or.inl ⟨rfl, rfl⟩)
      obtain ⟨H, hHG', hHev, hHconn⟩ := ih _ hlt G' htf'
        (fun v => le_of_le_of_eq (hδ' v) card_filter_eq_dec) card_filter_eq_dec
      exact ⟨H, hHG'.trans hle, hHev, hHconn⟩

private lemma even_sum_deg_simple {n : ℕ} (G : SimpleGraph (Fin n)) :
    Even (∑ v : Fin n, (Finset.univ.filter (G.Adj v)).card) := by
  have h := G.sum_degrees_eq_twice_card_edges
  refine ⟨G.edgeFinset.card, ?_⟩
  rw [← two_mul, ← h]
  apply Finset.sum_congr rfl
  intro v _
  rw [SimpleGraph.degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma exists_canon_equiv {n : ℕ} (G : SimpleGraph (Fin n)) (v₀ : Fin n) :
    let d := (Finset.univ.filter (G.Adj v₀)).card
    ∃ σ : Fin n ≃ Fin n,
      σ ⟨0, Fin.pos v₀⟩ = v₀ ∧
      (∀ u : Fin n, 1 ≤ u.val ∧ u.val ≤ d ↔ G.Adj v₀ (σ u)) := by
  intro d
  let N : Finset (Fin n) := Finset.univ.filter (G.Adj v₀)
  let R : Finset (Fin n) := (Finset.univ.erase v₀) \ N
  have hv₀_not_N : v₀ ∉ N := by simp [N]
  have hN_sub : N ⊆ Finset.univ.erase v₀ := fun x hx =>
    Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hx).2).symm, Finset.mem_univ x⟩
  have hR_card : R.card = n - 1 - d := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hN_sub,
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
  have hd_lt : d < n := by
    have h1 := Finset.card_le_card hN_sub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin] at h1
    have hpos : 0 < n := Fin.pos v₀
    have hdN : d = N.card := rfl
    omega
  let eN : Fin d ≃ N :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe N : Fintype.card N = d)).symm
  let eR : Fin (n - 1 - d) ≃ R :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hR_card] : Fintype.card R = n - 1 - d)).symm
  let f : Fin n → Fin n := fun i =>
    if h0 : i.val = 0 then v₀
    else if h1 : i.val ≤ d then (eN ⟨i.val - 1, by omega⟩).1
    else (eR ⟨i.val - 1 - d, by omega⟩).1
  have hinj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · simp only [hi0, hj0, ↓reduceDIte] at hij
      split_ifs at hij with hj1
      · exact (hv₀_not_N (hij ▸ (eN _).2)).elim
      · exact ((Finset.mem_erase.mp (Finset.mem_sdiff.mp (hij ▸ (eR _).2)).1).1 rfl).elim
    · simp only [hi0, hj0, ↓reduceDIte] at hij
      split_ifs at hij with hi1
      · exact (hv₀_not_N (hij.symm ▸ (eN _).2)).elim
      · exact ((Finset.mem_erase.mp (Finset.mem_sdiff.mp (hij.symm ▸ (eR _).2)).1).1 rfl).elim
    · simp only [hi0, hj0, ↓reduceDIte] at hij
      by_cases hi1 : i.val ≤ d <;> by_cases hj1 : j.val ≤ d
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        have heq := eN.injective (Subtype.ext hij)
        have hval := congrArg Fin.val heq
        exact Fin.ext (by dsimp at hval; omega)
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        exact ((Finset.mem_sdiff.mp (hij ▸ (eR _).2)).2 (eN _).2).elim
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        exact ((Finset.mem_sdiff.mp (hij.symm ▸ (eR _).2)).2 (eN _).2).elim
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        have heq := eR.injective (Subtype.ext hij)
        have hval := congrArg Fin.val heq
        exact Fin.ext (by dsimp at hval; omega)
  let σ : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, by simp [σ, f], fun u => ?_⟩
  change 1 ≤ u.val ∧ u.val ≤ d ↔ G.Adj v₀ (f u)
  dsimp only [f]
  by_cases hu0 : u.val = 0
  · simp [hu0]
  · by_cases hu1 : u.val ≤ d
    · rw [dif_neg hu0, dif_pos hu1]
      exact ⟨fun _ => (Finset.mem_filter.mp (eN _).2).2, fun _ => ⟨by omega, hu1⟩⟩
    · rw [dif_neg hu0, dif_neg hu1]
      have hnotN : (eR ⟨u.val - 1 - d, by omega⟩).1 ∉ N := (Finset.mem_sdiff.mp (eR _).2).2
      exact ⟨fun h => (hu1 h.2).elim, fun hadj => (hnotN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)).elim⟩

private noncomputable def equivOfInj {k : ℕ} (f : Fin k → Fin k) (hf : Function.Injective f) : Fin k ≃ Fin k :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

private noncomputable def extendPermR {n d r : ℕ} (hdr : 1 + d + r = n) (τ : Fin r ≃ Fin r) : Fin n ≃ Fin n :=
  let f : Fin n → Fin n := fun i =>
    if h : i.val ≤ d then i
    else ⟨1 + d + (τ ⟨i.val - (1 + d), by omega⟩).val, by
      have := (τ ⟨i.val - (1 + d), by omega⟩).isLt; omega⟩
  equivOfInj f (by
    intro i j hij
    dsimp only [f] at hij
    by_cases hi : i.val ≤ d <;> by_cases hj : j.val ≤ d
    · simpa [hi, hj] using hij
    · simp only [hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val hij; dsimp at this; omega
    · simp only [hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val hij; dsimp at this; omega
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hval := congrArg Fin.val hij; dsimp at hval
      have hτ : τ ⟨i.val - (1 + d), by omega⟩ = τ ⟨j.val - (1 + d), by omega⟩ :=
        Fin.ext (by omega)
      have := congrArg Fin.val (τ.injective hτ); dsimp at this
      exact Fin.ext (by omega))

private lemma supereulerian_of_adj_eq {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool)
    (heq : ∀ u v : Fin n, G.Adj u v ↔ adj u v = true)
    (edges : List (Fin n × Fin n))
    (hcheck : checkEvenSpanning hn adj edges = true) :
    SimpleSupereulerian G := by
  have hdec : (fun u v => decide (G.Adj u v)) = adj := by
    funext u v
    cases hadj : adj u v
    · simp [heq u v, hadj]
    · simp [heq u v, hadj]
  rw [← hdec] at hcheck
  exact supereulerian_of_checkEvenSpanning hn G edges hcheck

private lemma supereulerian_of_sub_adj {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool)
    (hsub : ∀ u v : Fin n, adj u v = true → G.Adj u v)
    (edges : List (Fin n × Fin n))
    (hcheck : checkEvenSpanning hn adj edges = true) :
    SimpleSupereulerian G := by
  let G₀ : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ≠ v ∧ (adj u v = true ∨ adj v u = true)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ => h1 rfl⟩ }
  have hle : G₀ ≤ G := by
    intro u v ⟨_, h2⟩
    rcases h2 with h | h
    · exact hsub u v h
    · exact (hsub v u h).symm
  have hcheck' : checkEvenSpanning hn (fun u v => decide (G₀.Adj u v)) edges = true := by
    simp only [checkEvenSpanning, Bool.and_eq_true, List.all_eq_true,
      bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hcheck ⊢
    refine ⟨⟨⟨fun p hp => ⟨(hcheck.1.1.1 p hp).1, ⟨(hcheck.1.1.1 p hp).1, Or.inl (hcheck.1.1.1 p hp).2⟩⟩,
      hcheck.1.1.2⟩, hcheck.1.2⟩, hcheck.2⟩
  obtain ⟨H, hHG₀, hHev, hHconn⟩ := supereulerian_of_checkEvenSpanning hn G₀ edges (by convert hcheck')
  exact ⟨H, hHG₀.trans hle, hHev, hHconn⟩

-- Unified matcher from canonical G₂ properties to mkAdj (eliminates all per-family boilerplate)
private lemma match_mkAdj {n d : ℕ} [NeZero n] (hd : d < n)
    (G : SimpleGraph (Fin n))
    (h0 : ∀ u : Fin n, 1 ≤ u.val ∧ u.val ≤ d ↔ G.Adj 0 u)
    (rEdges : List (Fin n × Fin n)) (pairs : List (Fin n × Fin n)) (cs : List ℕ)
    (hpairs_ge : ∀ p ∈ pairs, d + 1 ≤ p.1.val ∧ d + 1 ≤ p.2.val)
    (hcs_lt : ∀ i : Fin d, cs.getD i.val 0 < pairs.length)
    (hrEdges_ge : ∀ e ∈ rEdges, d + 1 ≤ e.1.val ∧ d + 1 ≤ e.2.val)
    (hR_iff : ∀ u v : Fin n, d + 1 ≤ u.val → d + 1 ≤ v.val →
      (G.Adj u v ↔ rEdges.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true))
    (hN_iff : ∀ (i : Fin d) (w : Fin n),
      G.Adj ⟨i.val + 1, by omega⟩ w ↔
        w.val = 0 ∨ w = (pairs.getD (cs.getD i.val 0) (0, 0)).1 ∨
        w = (pairs.getD (cs.getD i.val 0) (0, 0)).2) :
    ∀ u v : Fin n, G.Adj u v ↔ mkAdj (n := n) d rEdges pairs cs u v = true := by
  have hp_ge : ∀ i : Fin d,
      d + 1 ≤ (pairs.getD (cs.getD i.val 0) (0, 0)).1.val ∧
      d + 1 ≤ (pairs.getD (cs.getD i.val 0) (0, 0)).2.val :=
    fun i => hpairs_ge _ (getD_mem_of_lt pairs (cs.getD i.val 0) (0, 0) (hcs_lt i))
  intro u v
  by_cases hu0 : u.val = 0
  · have : u = 0 := Fin.ext hu0; subst this; rw [← h0 v]
    simp only [mkAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.any_eq_true, List.mem_finRange, true_and]
    constructor
    · intro h; exact Or.inl (Or.inl (Or.inl ⟨⟨rfl, h.1⟩, h.2⟩))
    · rintro (((⟨⟨_, h1⟩, h2⟩ | ⟨⟨_, h1⟩, _⟩) | ⟨e, he, ⟨h1, _⟩ | ⟨_, h1⟩⟩) | ⟨i, ⟨h1, _⟩ | ⟨_, hp⟩⟩)
      · exact ⟨h1, h2⟩
      · simp at h1
      · have := hrEdges_ge e he; have := congrArg Fin.val h1; simp at this; omega
      · have := hrEdges_ge e he; have := congrArg Fin.val h1; simp at this; omega
      · simp at h1
      · have := hp_ge i; rcases hp with h' | h' <;> (have := congrArg Fin.val h'; simp at this; omega)
  · by_cases hv0 : v.val = 0
    · have : v = 0 := Fin.ext hv0; subst this; rw [G.adj_comm, ← h0 u]
      simp only [mkAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        List.any_eq_true, List.mem_finRange, true_and]
      constructor
      · intro h; exact Or.inl (Or.inl (Or.inr ⟨⟨rfl, h.1⟩, h.2⟩))
      · rintro (((⟨⟨h', _⟩, _⟩ | ⟨⟨_, h1⟩, h2⟩) | ⟨e, he, ⟨_, h1⟩ | ⟨h1, _⟩⟩) | ⟨i, ⟨_, hp⟩ | ⟨h2, _⟩⟩)
        · omega
        · exact ⟨h1, h2⟩
        · have := hrEdges_ge e he; have := congrArg Fin.val h1; simp at this; omega
        · have := hrEdges_ge e he; have := congrArg Fin.val h1; simp at this; omega
        · have := hp_ge i; rcases hp with h' | h' <;> (have := congrArg Fin.val h'; simp at this; omega)
        · simp at h2
    · by_cases hud : u.val ≤ d
      · let iu : Fin d := ⟨u.val - 1, by omega⟩
        have hu_eq : u = ⟨iu.val + 1, by omega⟩ := Fin.ext (by dsimp [iu]; omega)
        rw [hu_eq, hN_iff iu v]
        simp only [mkAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          List.any_eq_true, List.mem_finRange, true_and]
        constructor
        · rintro (h | h)
          · exact (hv0 h).elim
          · exact Or.inr ⟨iu, Or.inl ⟨rfl, h⟩⟩
        · rintro (((⟨⟨h', _⟩, _⟩ | ⟨⟨h', _⟩, _⟩) | ⟨e, he, ⟨h1, _⟩ | ⟨_, h1⟩⟩) | ⟨i, ⟨hiu, hp⟩ | ⟨_, hp⟩⟩)
          · dsimp [iu] at h'; omega
          · omega
          · have := hrEdges_ge e he; have := congrArg Fin.val h1; dsimp [iu] at this; omega
          · have := hrEdges_ge e he; have := congrArg Fin.val h1; dsimp [iu] at this; omega
          · have : i = iu := Fin.ext (by omega); subst this; exact Or.inr hp
          · have := hp_ge i; rcases hp with h' | h' <;> (have := congrArg Fin.val h'; dsimp [iu] at this; omega)
      · by_cases hvd : v.val ≤ d
        · let iv : Fin d := ⟨v.val - 1, by omega⟩
          have hv_eq : v = ⟨iv.val + 1, by omega⟩ := Fin.ext (by dsimp [iv]; omega)
          rw [hv_eq, G.adj_comm, hN_iff iv u]
          simp only [mkAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            List.any_eq_true, List.mem_finRange, true_and]
          constructor
          · rintro (h | h)
            · exact (hu0 h).elim
            · exact Or.inr ⟨iv, Or.inr ⟨rfl, h⟩⟩
          · rintro (((⟨⟨h', _⟩, _⟩ | ⟨⟨h', _⟩, _⟩) | ⟨e, he, ⟨_, h1⟩ | ⟨h1, _⟩⟩) | ⟨i, ⟨h', _⟩ | ⟨hiv, hp⟩⟩)
            · omega
            · dsimp [iv] at h'; omega
            · have := hrEdges_ge e he; have := congrArg Fin.val h1; dsimp [iv] at this; omega
            · have := hrEdges_ge e he; have := congrArg Fin.val h1; dsimp [iv] at this; omega
            · have := i.isLt; omega
            · have : i = iv := Fin.ext (by omega); subst this; exact Or.inr hp
        · rw [hR_iff u v (by omega) (by omega)]
          simp only [mkAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            List.any_eq_true, List.mem_finRange, true_and]
          constructor
          · intro h; exact Or.inl (Or.inr h)
          · rintro (((⟨⟨h', _⟩, _⟩ | ⟨⟨h', _⟩, _⟩) | h) | ⟨i, ⟨h', _⟩ | ⟨h', _⟩⟩)
            · omega
            · omega
            · exact h
            · have := i.isLt; omega
            · have := i.isLt; omega

-- Unified proof of validFast from G₂ properties
private lemma validFast_of_props {n d : ℕ} [NeZero n] (hd : d < n)
    (G : SimpleGraph (Fin n))
    (h0 : ∀ u : Fin n, 1 ≤ u.val ∧ u.val ≤ d ↔ G.Adj 0 u)
    (hδ : ∀ v, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (hΔ : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ d)
    (hem : ∀ u v, G.Adj u v → (Finset.univ.filter (G.Adj u)).card = 3 ∨
      (Finset.univ.filter (G.Adj v)).card = 3)
    (rVerts : List (Fin n)) (rEdges : List (Fin n × Fin n))
    (pairs : List (Fin n × Fin n)) (cs : List ℕ)
    (hrVerts_ge : ∀ v ∈ rVerts, d + 1 ≤ v.val)
    (hrEdges_nd : noDupEdges rEdges = true)
    (hrEdges_valid : ∀ e ∈ rEdges, e.1 ≠ e.2 ∧ d + 1 ≤ e.1.val ∧ d + 1 ≤ e.2.val)
    (hR_iff : ∀ u v : Fin n, d + 1 ≤ u.val → d + 1 ≤ v.val →
      (G.Adj u v ↔ rEdges.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true))
    (hN_iff : ∀ (i : Fin d) (w : Fin n),
      G.Adj ⟨i.val + 1, by omega⟩ w ↔
        w.val = 0 ∨ w = (pairs.getD (cs.getD i.val 0) (0, 0)).1 ∨
        w = (pairs.getD (cs.getD i.val 0) (0, 0)).2) :
    validFast (n := n) d rVerts rEdges pairs cs = true := by
  have hdegR_eq : ∀ v : Fin n, d + 1 ≤ v.val →
      degR d rEdges pairs cs v = (Finset.univ.filter (G.Adj v)).card := by
    intro v hv
    have hv_not0 : ¬ G.Adj v 0 := fun h => by have := (h0 v).mpr h.symm; omega
    let S_R := (Finset.univ.filter (G.Adj v)).filter (fun w => d + 1 ≤ w.val)
    let S_N := (Finset.univ.filter (G.Adj v)).filter (fun w => ¬ (d + 1 ≤ w.val))
    have hpart : (Finset.univ.filter (G.Adj v)).card = S_R.card + S_N.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
      congr 1; ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_R, S_N]
      by_cases h : d + 1 ≤ w.val <;> simp [h]
    rw [hpart]
    unfold degR
    congr 1
    · let incR := rEdges.filter (fun e => e.1 == v || e.2 == v)
      let otherEnd (p : Fin n × Fin n) : Fin n := if p.1 = v then p.2 else p.1
      have hnd : (incR.map otherEnd).Nodup :=
        nodup_otherEnd_of_noDupEdges rEdges hrEdges_nd (fun e he => (hrEdges_valid e he).1) v
      have hset : (incR.map otherEnd).toFinset = S_R := by
        ext w
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Bool.or_eq_true,
          beq_iff_eq, Finset.mem_filter, Finset.mem_univ, true_and, incR, S_R]
        constructor
        · rintro ⟨e, ⟨he, hor⟩, rfl⟩
          have hev := hrEdges_valid e he
          have hw_ge : d + 1 ≤ (otherEnd e).val := by
            unfold otherEnd; split_ifs; exact hev.2.2; exact hev.2.1
          refine ⟨(hR_iff v (otherEnd e) hv hw_ge).mpr ?_, hw_ge⟩
          simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          refine ⟨e, he, ?_⟩
          rcases hor with h1 | h2
          · exact Or.inl ⟨h1, by simp [otherEnd, h1]⟩
          · have h1' : e.1 ≠ v := fun h => hev.1 (h.trans h2.symm)
            exact Or.inr ⟨by simp [otherEnd, h1'], h2⟩
        · rintro ⟨hvw, hw_ge⟩
          have hany := (hR_iff v w hv hw_ge).mp hvw
          simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hany
          obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hany
          · exact ⟨e, ⟨he, Or.inl h1⟩, by dsimp [otherEnd]; rw [if_pos h1, h2]⟩
          · have hev := hrEdges_valid e he
            have h1' : e.1 ≠ v := fun h => hev.1 (h.trans h2.symm)
            exact ⟨e, ⟨he, Or.inr h2⟩, by dsimp [otherEnd]; rw [if_neg h1', h1]⟩
      rw [List.countP_eq_length_filter, ← hset, List.toFinset_card_of_nodup hnd, List.length_map]
    · let incN := (List.finRange d).filter (fun i =>
        let pr := pairs.getD (cs.getD i.val 0) (0, 0); pr.1 == v || pr.2 == v)
      let f : Fin d → Fin n := fun i => ⟨i.val + 1, by omega⟩
      have hf_inj : Function.Injective f := fun a b hab =>
        Fin.ext (by have := congrArg Fin.val hab; dsimp [f] at this; omega)
      have hnd : (incN.map f).Nodup := ((List.nodup_finRange d).filter _).map hf_inj
      have hset : (incN.map f).toFinset = S_N := by
        ext w
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          Bool.or_eq_true, beq_iff_eq, Finset.mem_filter, Finset.mem_univ, incN, S_N]
        constructor
        · rintro ⟨i, hor, rfl⟩
          refine ⟨?_, by dsimp [f]; omega⟩
          rw [G.adj_comm, hN_iff i v]
          rcases hor with h1 | h2
          · exact Or.inr (Or.inl h1.symm)
          · exact Or.inr (Or.inr h2.symm)
        · rintro ⟨hvw, hw_lt⟩
          have hw0 : w.val ≠ 0 := fun h => hv_not0 (by rwa [show w = 0 from Fin.ext h] at hvw)
          let i : Fin d := ⟨w.val - 1, by omega⟩
          have hfi : f i = w := Fin.ext (by dsimp [f, i]; omega)
          refine ⟨i, ?_, hfi⟩
          rw [← hfi, G.adj_comm, hN_iff i v] at hvw
          rcases hvw with h0' | h1 | h2
          · omega
          · exact Or.inl h1.symm
          · exact Or.inr h2.symm
      rw [List.countP_eq_length_filter, ← hset, List.toFinset_card_of_nodup hnd, List.length_map]
  simp only [validFast, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq]
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · rw [hdegR_eq v (hrVerts_ge v hv)]
    exact ⟨hδ v, hΔ v⟩
  · have hev := hrEdges_valid e he
    have hadj : G.Adj e.1 e.2 := (hR_iff e.1 e.2 hev.2.1 hev.2.2).mpr
      (List.any_eq_true.mpr ⟨e, he, by simp⟩)
    rw [hdegR_eq e.1 hev.2.1, hdegR_eq e.2 hev.2.2]
    exact hem e.1 e.2 hadj

-- Helper: extract the unique 2-neighbor choice for each u in 1..d when every u has deg 3
private lemma exists_pair_choice {n d : ℕ} (G : SimpleGraph (Fin n))
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (h0 : ∀ u : Fin n, 1 ≤ u.val ∧ u.val ≤ d ↔ G.Adj ⟨0, Fin.pos u⟩ u)
    (hNdeg : ∀ u : Fin n, 1 ≤ u.val → u.val ≤ d → (Finset.univ.filter (G.Adj u)).card = 3)
    (hn : 0 < n) (hd : d < n)
    (u : Fin n) (hu1 : 1 ≤ u.val) (hud : u.val ≤ d) :
    ∃ a b : Fin n, d + 1 ≤ a.val ∧ d + 1 ≤ b.val ∧ a.val < b.val ∧
      ¬ G.Adj a b ∧
      ∀ w : Fin n, G.Adj u w ↔ w.val = 0 ∨ w = a ∨ w = b := by
  let S := (Finset.univ.filter (G.Adj u)).erase ⟨0, hn⟩
  have h0u : G.Adj u ⟨0, hn⟩ := ((h0 u).mp ⟨hu1, hud⟩).symm
  have hScard : S.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0u⟩), hNdeg u hu1 hud]
  obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp hScard
  have hxR : d + 1 ≤ x.val := by
    have hxS : x ∈ S := hSxy ▸ Finset.mem_insert_self _ _
    have hx0 : x ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hxS).1
    have hux : G.Adj u x := (Finset.mem_filter.mp (Finset.mem_erase.mp hxS).2).2
    have hnotN : ¬ G.Adj ⟨0, hn⟩ x := htf ⟨0, hn⟩ u x h0u.symm hux
    have hnot1 : ¬ (1 ≤ x.val ∧ x.val ≤ d) := fun h => hnotN ((h0 x).mp h)
    have hx0' : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
    omega
  have hyR : d + 1 ≤ y.val := by
    have hyS : y ∈ S := hSxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hy0 : y ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hyS).1
    have huy : G.Adj u y := (Finset.mem_filter.mp (Finset.mem_erase.mp hyS).2).2
    have hnotN : ¬ G.Adj ⟨0, hn⟩ y := htf ⟨0, hn⟩ u y h0u.symm huy
    have hnot1 : ¬ (1 ≤ y.val ∧ y.val ≤ d) := fun h => hnotN ((h0 y).mp h)
    have hy0' : y.val ≠ 0 := fun h => hy0 (Fin.ext h)
    omega
  have hux : G.Adj u x := (Finset.mem_filter.mp (Finset.mem_erase.mp (hSxy ▸ Finset.mem_insert_self _ _)).2).2
  have huy : G.Adj u y := (Finset.mem_filter.mp (Finset.mem_erase.mp (hSxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2).2
  have hiff : ∀ w : Fin n, G.Adj u w ↔ w.val = 0 ∨ w = x ∨ w = y := by
    intro w
    constructor
    · intro huw
      by_cases hw0 : w = ⟨0, hn⟩
      · exact Or.inl (congrArg Fin.val hw0)
      · have hwS : w ∈ S := Finset.mem_erase.mpr ⟨hw0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩
        rw [hSxy, Finset.mem_insert, Finset.mem_singleton] at hwS
        exact Or.inr hwS
    · rintro (hw0 | rfl | rfl)
      · have : w = ⟨0, hn⟩ := Fin.ext hw0; rwa [this]
      · exact hux
      · exact huy
  rcases lt_or_gt_of_ne (fun h : x.val = y.val => hxy (Fin.ext h)) with hlt | hgt
  · exact ⟨x, y, hxR, hyR, hlt, htf x u y hux.symm huy, hiff⟩
  · exact ⟨y, x, hyR, hxR, hgt, htf y u x huy.symm hux,
      fun w => (hiff w).trans ⟨fun h => by tauto, fun h => by tauto⟩⟩

-- Helper: when |R| = 3, R cannot contain a P_3 (its middle vertex has no neighbor in N, so deg <= 2)
private lemma no_P3_in_R3 {n d : ℕ} [NeZero n] (hd3 : 1 + d + 3 = n)
    (G : SimpleGraph (Fin n))
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hδ : ∀ v, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (h0 : ∀ u : Fin n, 1 ≤ u.val ∧ u.val ≤ d ↔ G.Adj 0 u)
    (hNdeg : ∀ u : Fin n, 1 ≤ u.val → u.val ≤ d → (Finset.univ.filter (G.Adj u)).card = 3)
    {x y z : Fin n} (hx : d + 1 ≤ x.val) (hy : d + 1 ≤ y.val) (hz : d + 1 ≤ z.val)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (haxy : G.Adj x y) (hayz : G.Adj y z) : False := by
  have hval3 : ∀ w : Fin n, d + 1 ≤ w.val → w = x ∨ w = y ∨ w = z := by
    intro w hw
    have hne1 : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have hne2 : y.val ≠ z.val := fun h => hyz (Fin.ext h)
    have hne3 : x.val ≠ z.val := fun h => hxz (Fin.ext h)
    have := w.isLt; have := x.isLt; have := y.isLt; have := z.isLt
    have : w.val = x.val ∨ w.val = y.val ∨ w.val = z.val := by omega
    rcases this with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have hnoN : ∀ u : Fin n, 1 ≤ u.val → u.val ≤ d → ¬ G.Adj u y := by
    intro u hu1 hud huy
    obtain ⟨a, b, haR, hbR, hab, hnab, hiff⟩ :=
      exists_pair_choice G htf h0 hNdeg (by omega) (by omega) u hu1 hud
    have hyab : y = a ∨ y = b := by
      rcases (hiff y).mp huy with h0' | h
      · omega
      · exact h
    rcases hyab with rfl | rfl
    · rcases hval3 b hbR with rfl | h' | rfl
      · exact hnab haxy.symm
      · exact (Fin.ne_of_lt hab) h'.symm
      · exact hnab hayz
    · rcases hval3 a haR with rfl | h' | rfl
      · exact hnab haxy
      · exact (Fin.ne_of_lt hab) h'
      · exact hnab hayz.symm
  have hsub : Finset.univ.filter (G.Adj y) ⊆ {x, z} := by
    intro w hw
    have hyw : G.Adj y w := (Finset.mem_filter.mp hw).2
    have hw0 : w.val ≠ 0 := fun h0' => by
      have : w = 0 := Fin.ext h0'; subst this
      have := (h0 y).mpr hyw.symm; omega
    have hwR : d + 1 ≤ w.val := by
      by_contra hlt
      exact hnoN w (by omega) (by omega) hyw.symm
    have hwy : w ≠ y := (G.ne_of_adj hyw).symm
    rcases hval3 w hwR with rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact (hwy rfl).elim
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two
  have := hδ y
  omega

-- Main Layer 4 theorem: every simple triangle-free graph on Fin n (n <= 9) with delta >= 3 is supereulerian
private lemma sum_R3_cnt (G₁ : SimpleGraph (Fin 8)) :
    (∑ i : Fin 3, (Finset.univ.filter (fun j : Fin 3 =>
      G₁.Adj ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩)).card) =
    2 * cnt3 (decide (G₁.Adj 5 6)) (decide (G₁.Adj 5 7)) (decide (G₁.Adj 6 7)) := by
  rw [Fin.sum_univ_three]
  simp only [Finset.card_filter, Fin.sum_univ_three, cnt3]
  change (if G₁.Adj 5 5 then 1 else 0) + (if G₁.Adj 5 6 then 1 else 0) + (if G₁.Adj 5 7 then 1 else 0) +
    ((if G₁.Adj 6 5 then 1 else 0) + (if G₁.Adj 6 6 then 1 else 0) + (if G₁.Adj 6 7 then 1 else 0)) +
    ((if G₁.Adj 7 5 then 1 else 0) + (if G₁.Adj 7 6 then 1 else 0) + (if G₁.Adj 7 7 then 1 else 0)) = _
  simp only [G₁.irrefl, ↓reduceIte, add_zero, zero_add,
    G₁.adj_comm 6 5, G₁.adj_comm 7 5, G₁.adj_comm 7 6, decide_eq_true_eq, ite_one_zero_toNat]
  ring

private lemma sum_R4_cnt8 (G₁ : SimpleGraph (Fin 8)) :
    (∑ i : Fin 4, (Finset.univ.filter (fun j : Fin 4 =>
      G₁.Adj ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩)).card) =
    2 * cnt4 (decide (G₁.Adj 4 5)) (decide (G₁.Adj 4 6)) (decide (G₁.Adj 4 7))
      (decide (G₁.Adj 5 6)) (decide (G₁.Adj 5 7)) (decide (G₁.Adj 6 7)) := by
  rw [Fin.sum_univ_four]
  simp only [Finset.card_filter, Fin.sum_univ_four, cnt4]
  change (if G₁.Adj 4 4 then 1 else 0) + (if G₁.Adj 4 5 then 1 else 0) + (if G₁.Adj 4 6 then 1 else 0) + (if G₁.Adj 4 7 then 1 else 0) +
    ((if G₁.Adj 5 4 then 1 else 0) + (if G₁.Adj 5 5 then 1 else 0) + (if G₁.Adj 5 6 then 1 else 0) + (if G₁.Adj 5 7 then 1 else 0)) +
    ((if G₁.Adj 6 4 then 1 else 0) + (if G₁.Adj 6 5 then 1 else 0) + (if G₁.Adj 6 6 then 1 else 0) + (if G₁.Adj 6 7 then 1 else 0)) +
    ((if G₁.Adj 7 4 then 1 else 0) + (if G₁.Adj 7 5 then 1 else 0) + (if G₁.Adj 7 6 then 1 else 0) + (if G₁.Adj 7 7 then 1 else 0)) = _
  simp only [G₁.irrefl, ↓reduceIte, add_zero, zero_add,
    G₁.adj_comm 5 4, G₁.adj_comm 6 4, G₁.adj_comm 7 4,
    G₁.adj_comm 6 5, G₁.adj_comm 7 5, G₁.adj_comm 7 6, decide_eq_true_eq, ite_one_zero_toNat]
  ring

private lemma sum_R4_cnt9 (G₁ : SimpleGraph (Fin 9)) :
    (∑ i : Fin 4, (Finset.univ.filter (fun j : Fin 4 =>
      G₁.Adj ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩)).card) =
    2 * cnt4 (decide (G₁.Adj 5 6)) (decide (G₁.Adj 5 7)) (decide (G₁.Adj 5 8))
      (decide (G₁.Adj 6 7)) (decide (G₁.Adj 6 8)) (decide (G₁.Adj 7 8)) := by
  rw [Fin.sum_univ_four]
  simp only [Finset.card_filter, Fin.sum_univ_four, cnt4]
  change (if G₁.Adj 5 5 then 1 else 0) + (if G₁.Adj 5 6 then 1 else 0) + (if G₁.Adj 5 7 then 1 else 0) + (if G₁.Adj 5 8 then 1 else 0) +
    ((if G₁.Adj 6 5 then 1 else 0) + (if G₁.Adj 6 6 then 1 else 0) + (if G₁.Adj 6 7 then 1 else 0) + (if G₁.Adj 6 8 then 1 else 0)) +
    ((if G₁.Adj 7 5 then 1 else 0) + (if G₁.Adj 7 6 then 1 else 0) + (if G₁.Adj 7 7 then 1 else 0) + (if G₁.Adj 7 8 then 1 else 0)) +
    ((if G₁.Adj 8 5 then 1 else 0) + (if G₁.Adj 8 6 then 1 else 0) + (if G₁.Adj 8 7 then 1 else 0) + (if G₁.Adj 8 8 then 1 else 0)) = _
  simp only [G₁.irrefl, ↓reduceIte, add_zero, zero_add,
    G₁.adj_comm 6 5, G₁.adj_comm 7 5, G₁.adj_comm 8 5,
    G₁.adj_comm 7 6, G₁.adj_comm 8 6, G₁.adj_comm 8 7, decide_eq_true_eq, ite_one_zero_toNat]
  ring

private lemma case_8_4 (G₁ : SimpleGraph (Fin 8))
    (htf₁ : ∀ a b c, G₁.Adj a b → G₁.Adj b c → ¬ G₁.Adj a c)
    (hδ₁ : ∀ v, 3 ≤ (Finset.univ.filter (G₁.Adj v)).card)
    (hΔ₁ : ∀ v, (Finset.univ.filter (G₁.Adj v)).card ≤ 4)
    (hem₁ : ∀ u v, G₁.Adj u v → (Finset.univ.filter (G₁.Adj u)).card = 3 ∨
      (Finset.univ.filter (G₁.Adj v)).card = 3)
    (h0₁ : ∀ u : Fin 8, 1 ≤ u.val ∧ u.val ≤ 4 ↔ G₁.Adj 0 u)
    (hNdeg : ∀ u : Fin 8, 1 ≤ u.val → u.val ≤ 4 → (Finset.univ.filter (G₁.Adj u)).card = 3)
    (hsum : (∑ i : Fin 3, (Finset.univ.filter (G₁.Adj ⟨5 + i.val, by omega⟩)).card) =
      (∑ i : Fin 3, (Finset.univ.filter (fun j : Fin 3 =>
        G₁.Adj ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩)).card) + 2 * 4) :
    SimpleSupereulerian G₁ := by
  let e01 := decide (G₁.Adj 5 6)
  let e02 := decide (G₁.Adj 5 7)
  let e12 := decide (G₁.Adj 6 7)
  have hge9 : 9 ≤ ∑ i : Fin 3, (Finset.univ.filter (G₁.Adj ⟨5 + i.val, by omega⟩)).card := by
    calc 9 = ∑ _i : Fin 3, 3 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hδ₁ _)
  have hsumR_cnt := sum_R3_cnt G₁
  change _ = 2 * cnt3 e01 e02 e12 at hsumR_cnt
  have hcnt_pos : 1 ≤ cnt3 e01 e02 e12 := by omega
  have hcnt_le3 : cnt3 e01 e02 e12 ≤ 3 := by unfold cnt3; split_ifs <;> omega
  have hcnt_ne3 : cnt3 e01 e02 e12 ≠ 3 := by
    intro h3; unfold cnt3 e01 e02 e12 at h3
    by_cases a : G₁.Adj 5 6 <;> by_cases b : G₁.Adj 5 7 <;> by_cases c : G₁.Adj 6 7 <;> simp [a, b, c] at h3
    exact htf₁ 5 6 7 a c b
  have hcnt_ne2 : cnt3 e01 e02 e12 ≠ 2 := by
    intro h2; unfold cnt3 e01 e02 e12 at h2
    by_cases a : G₁.Adj 5 6 <;> by_cases b : G₁.Adj 5 7 <;> by_cases c : G₁.Adj 6 7 <;> simp [a, b, c] at h2
    · exact no_P3_in_R3 (d := 4) rfl G₁ htf₁ hδ₁ h0₁ hNdeg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a.symm b
    · exact no_P3_in_R3 (d := 4) rfl G₁ htf₁ hδ₁ h0₁ hNdeg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a c
    · exact no_P3_in_R3 (d := 4) rfl G₁ htf₁ hδ₁ h0₁ hNdeg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b c.symm
  have hcnt1 : cnt3 e01 e02 e12 = 1 := by omega
  obtain ⟨p, hp_mem, hp_ok⟩ := List.any_eq_true.mp (canon3_edge1 e01 e02 e12 hcnt1)
  have hp_inj : Function.Injective (applyP3 p) := by
    have hall := List.all_eq_true.mp perms3_inj p hp_mem
    simp only [Bool.and_eq_true, bne_iff_ne] at hall
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [applyP3]
  let τ : Fin 3 ≃ Fin 3 := equivOfInj (applyP3 p) hp_inj
  let ρ : Fin 8 ≃ Fin 8 := extendPermR (n := 8) (d := 4) (r := 3) rfl τ
  apply simpleSupereulerian_of_equiv G₁ ρ
  let G₂ := G₁.comap ρ
  have htf₂ : ∀ a b c, G₂.Adj a b → G₂.Adj b c → ¬ G₂.Adj a c :=
    fun a b c h1 h2 h3 => htf₁ _ _ _ h1 h2 h3
  have h0₂ : ∀ u : Fin 8, 1 ≤ u.val ∧ u.val ≤ 4 ↔ G₂.Adj 0 u := by
    intro u
    have hρ0 : ρ 0 = 0 := by simp [ρ, extendPermR, equivOfInj]
    have hρ_le : ∀ x : Fin 8, x.val ≤ 4 → ρ x = x := fun x hx => by simp [ρ, extendPermR, equivOfInj, hx]
    have hρ_gt : ∀ x : Fin 8, 5 ≤ x.val → 5 ≤ (ρ x).val := fun x hx => by
      have hgt : ¬ x.val ≤ 4 := by omega
      simp only [ρ, extendPermR, equivOfInj, Equiv.ofBijective_apply, hgt, ↓reduceDIte]
      omega
    constructor
    · intro hu; rw [show G₂.Adj 0 u ↔ G₁.Adj (ρ 0) (ρ u) from Iff.rfl, hρ0, hρ_le u hu.2]; exact (h0₁ u).mp hu
    · intro hu; rw [show G₂.Adj 0 u ↔ G₁.Adj (ρ 0) (ρ u) from Iff.rfl, hρ0] at hu
      have h' := (h0₁ (ρ u)).mpr hu
      by_contra hno; by_cases hu0 : u.val = 0
      · have : u = 0 := Fin.ext hu0; subst this; rw [hρ0] at h'; omega
      · have := hρ_gt u (by omega); omega
  have hNdeg₂ : ∀ u : Fin 8, 1 ≤ u.val → u.val ≤ 4 → (Finset.univ.filter (G₂.Adj u)).card = 3 := by
    intro u hu1 hu4
    have hρu : ρ u = u := by simp [ρ, extendPermR, equivOfInj, hu4]
    exact (card_filter_comap G₁ ρ u).trans (hρu.symm ▸ hNdeg u hu1 hu4)
  have hR_adj : G₂.Adj 5 6 ∧ ¬ G₂.Adj 5 7 ∧ ¬ G₂.Adj 6 7 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp_ok
    have hadj3 : ∀ i j : Fin 3, G₁.Adj ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ ↔
        adj3Of e01 e02 e12 i j = true := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [adj3Of, e01, e02, e12, G₁.irrefl, G₁.adj_comm]
    have hρR : ∀ i : Fin 3, ρ ⟨5 + i.val, by omega⟩ = ⟨5 + (applyP3 p i).val, by omega⟩ := by
      intro i; simp [ρ, extendPermR, equivOfInj, τ, show ¬ (5 + i.val ≤ 4) by omega]
    refine ⟨?_, ?_, ?_⟩
    · change G₁.Adj (ρ 5) (ρ 6)
      rw [show (5 : Fin 8) = ⟨5 + (0 : Fin 3).val, by omega⟩ from rfl,
          show (6 : Fin 8) = ⟨5 + (1 : Fin 3).val, by omega⟩ from rfl, hρR 0, hρR 1, hadj3, hp_ok.1.1]
    · change ¬ G₁.Adj (ρ 5) (ρ 7)
      rw [show (5 : Fin 8) = ⟨5 + (0 : Fin 3).val, by omega⟩ from rfl,
          show (7 : Fin 8) = ⟨5 + (2 : Fin 3).val, by omega⟩ from rfl, hρR 0, hρR 2, hadj3, hp_ok.1.2]
      exact Bool.false_ne_true
    · change ¬ G₁.Adj (ρ 6) (ρ 7)
      rw [show (6 : Fin 8) = ⟨5 + (1 : Fin 3).val, by omega⟩ from rfl,
          show (7 : Fin 8) = ⟨5 + (2 : Fin 3).val, by omega⟩ from rfl, hρR 1, hρR 2, hadj3, hp_ok.2]
      exact Bool.false_ne_true
  have hchoice : ∀ i : Fin 4, ∃ c : Fin 2,
      ∀ w : Fin 8, G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
        w.val = 0 ∨ w = (([(5, 7), (6, 7)] : List (Fin 8 × Fin 8)).getD c.val (0, 0)).1 ∨
        w = (([(5, 7), (6, 7)] : List (Fin 8 × Fin 8)).getD c.val (0, 0)).2 := by
    intro i
    obtain ⟨a, b, haR, hbR, hab, hnab, hiff⟩ :=
      exists_pair_choice G₂ htf₂ h0₂ hNdeg₂ (by omega) (by omega) ⟨i.val + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega)
    have := a.isLt; have := b.isLt
    have : (a.val = 5 ∧ b.val = 6) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 6 ∧ b.val = 7) := by omega
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hnab (by rw [show a = 5 from Fin.ext h1, show b = 6 from Fin.ext h2]; exact hR_adj.1)).elim
    · exact ⟨0, by rw [show a = 5 from Fin.ext h1, show b = 7 from Fin.ext h2] at hiff; exact hiff⟩
    · exact ⟨1, by rw [show a = 6 from Fin.ext h1, show b = 7 from Fin.ext h2] at hiff; exact hiff⟩
  obtain ⟨c0, hc0⟩ := hchoice 0; obtain ⟨c1, hc1⟩ := hchoice 1
  obtain ⟨c2, hc2⟩ := hchoice 2; obtain ⟨c3, hc3⟩ := hchoice 3
  let cs := [c0.val, c1.val, c2.val, c3.val]
  have hR_iff : ∀ u v : Fin 8, 5 ≤ u.val → 5 ≤ v.val →
      (G₂.Adj u v ↔ ([(5, 6)] : List (Fin 8 × Fin 8)).any
        (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) := by
    intro u v hu hv
    obtain ⟨iu, hu'⟩ : ∃ iu : Fin 3, u = ⟨5 + iu.val, by omega⟩ :=
      ⟨⟨u.val - 5, by omega⟩, Fin.ext (by dsimp; omega)⟩
    obtain ⟨iv, hv'⟩ : ∃ iv : Fin 3, v = ⟨5 + iv.val, by omega⟩ :=
      ⟨⟨v.val - 5, by omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [hu', hv']; clear hu' hv'; fin_cases iu <;> fin_cases iv <;> simp [hR_adj, G₂.irrefl, G₂.adj_comm]
  have hN_iff : ∀ (i : Fin 4) (w : Fin 8),
      G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
        w.val = 0 ∨ w = (([(5, 7), (6, 7)] : List (Fin 8 × Fin 8)).getD (cs.getD i.val 0) (0, 0)).1 ∨
        w = (([(5, 7), (6, 7)] : List (Fin 8 × Fin 8)).getD (cs.getD i.val 0) (0, 0)).2 := by
    intro i w; fin_cases i; exact hc0 w; exact hc1 w; exact hc2 w; exact hc3 w
  have hadj_eq := match_mkAdj (n := 8) (d := 4) (by omega) G₂ h0₂ [(5, 6)] [(5, 7), (6, 7)] cs
    (by simp) (fun i => by fin_cases i <;> simp [cs, c0.isLt, c1.isLt, c2.isLt, c3.isLt])
    (by simp) hR_iff hN_iff
  have hval := validFast_of_props (n := 8) (d := 4) (by omega) G₂ h0₂
    (fun v => le_of_le_of_eq (hδ₁ (ρ v)) (card_filter_comap G₁ ρ v).symm)
    (fun v => le_of_eq_of_le (card_filter_comap G₁ ρ v) (hΔ₁ (ρ v)))
    (fun u v huv => (hem₁ (ρ u) (ρ v) huv).imp
      (fun h => (card_filter_comap G₁ ρ u).trans h) (fun h => (card_filter_comap G₁ ρ v).trans h))
    [5, 6, 7] [(5, 6)] [(5, 7), (6, 7)] cs (by simp) (by rfl) (by simp) hR_iff hN_iff
  exact supereulerian_of_adj_eq (by omega) G₂ _ hadj_eq (wit_8_4_e1 c0 c1 c2 c3)
    (check_8_4_e1 c0 c1 c2 c3 hval)

private lemma case_9_5 (G₁ : SimpleGraph (Fin 9))
    (htf₁ : ∀ a b c, G₁.Adj a b → G₁.Adj b c → ¬ G₁.Adj a c)
    (hδ₁ : ∀ v, 3 ≤ (Finset.univ.filter (G₁.Adj v)).card)
    (hΔ₁ : ∀ v, (Finset.univ.filter (G₁.Adj v)).card ≤ 5)
    (hem₁ : ∀ u v, G₁.Adj u v → (Finset.univ.filter (G₁.Adj u)).card = 3 ∨
      (Finset.univ.filter (G₁.Adj v)).card = 3)
    (h0₁ : ∀ u : Fin 9, 1 ≤ u.val ∧ u.val ≤ 5 ↔ G₁.Adj 0 u)
    (hNdeg : ∀ u : Fin 9, 1 ≤ u.val → u.val ≤ 5 → (Finset.univ.filter (G₁.Adj u)).card = 3) :
    SimpleSupereulerian G₁ := by
  let e01 := decide (G₁.Adj 6 7)
  let e02 := decide (G₁.Adj 6 8)
  let e12 := decide (G₁.Adj 7 8)
  have hcnt_ne3 : cnt3 e01 e02 e12 ≠ 3 := by
    intro h3; unfold cnt3 e01 e02 e12 at h3
    by_cases a : G₁.Adj 6 7 <;> by_cases b : G₁.Adj 6 8 <;> by_cases c : G₁.Adj 7 8 <;> simp [a, b, c] at h3
    exact htf₁ 6 7 8 a c b
  have hcnt_ne2 : cnt3 e01 e02 e12 ≠ 2 := by
    intro h2; unfold cnt3 e01 e02 e12 at h2
    by_cases a : G₁.Adj 6 7 <;> by_cases b : G₁.Adj 6 8 <;> by_cases c : G₁.Adj 7 8 <;> simp [a, b, c] at h2
    · exact no_P3_in_R3 (d := 5) rfl G₁ htf₁ hδ₁ h0₁ hNdeg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a.symm b
    · exact no_P3_in_R3 (d := 5) rfl G₁ htf₁ hδ₁ h0₁ hNdeg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a c
    · exact no_P3_in_R3 (d := 5) rfl G₁ htf₁ hδ₁ h0₁ hNdeg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b c.symm
  by_cases hcnt0 : cnt3 e01 e02 e12 = 0
  · -- |E(R)| = 0
    have hR_no : ¬ G₁.Adj 6 7 ∧ ¬ G₁.Adj 6 8 ∧ ¬ G₁.Adj 7 8 := by
      unfold cnt3 e01 e02 e12 at hcnt0
      by_cases a : G₁.Adj 6 7 <;> by_cases b : G₁.Adj 6 8 <;> by_cases c : G₁.Adj 7 8 <;> simp [a, b, c] at hcnt0 ⊢
    have hchoice : ∀ i : Fin 5, ∃ c : Fin 3,
        ∀ w : Fin 9, G₁.Adj ⟨i.val + 1, by omega⟩ w ↔
          w.val = 0 ∨ w = (([(6, 7), (6, 8), (7, 8)] : List (Fin 9 × Fin 9)).getD c.val (0, 0)).1 ∨
          w = (([(6, 7), (6, 8), (7, 8)] : List (Fin 9 × Fin 9)).getD c.val (0, 0)).2 := by
      intro i
      obtain ⟨a, b, haR, hbR, hab, _, hiff⟩ :=
        exists_pair_choice G₁ htf₁ h0₁ hNdeg (by omega) (by omega) ⟨i.val + 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
      have := a.isLt; have := b.isLt
      have : (a.val = 6 ∧ b.val = 7) ∨ (a.val = 6 ∧ b.val = 8) ∨ (a.val = 7 ∧ b.val = 8) := by omega
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨0, by rw [show a = 6 from Fin.ext h1, show b = 7 from Fin.ext h2] at hiff; exact hiff⟩
      · exact ⟨1, by rw [show a = 6 from Fin.ext h1, show b = 8 from Fin.ext h2] at hiff; exact hiff⟩
      · exact ⟨2, by rw [show a = 7 from Fin.ext h1, show b = 8 from Fin.ext h2] at hiff; exact hiff⟩
    obtain ⟨c0, hc0⟩ := hchoice 0; obtain ⟨c1, hc1⟩ := hchoice 1
    obtain ⟨c2, hc2⟩ := hchoice 2; obtain ⟨c3, hc3⟩ := hchoice 3
    obtain ⟨c4, hc4⟩ := hchoice 4
    let cs := [c0.val, c1.val, c2.val, c3.val, c4.val]
    have hR_iff : ∀ u v : Fin 9, 6 ≤ u.val → 6 ≤ v.val →
        (G₁.Adj u v ↔ ([] : List (Fin 9 × Fin 9)).any
          (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) := by
      intro u v hu hv
      obtain ⟨iu, hu'⟩ : ∃ iu : Fin 3, u = ⟨6 + iu.val, by omega⟩ :=
        ⟨⟨u.val - 6, by omega⟩, Fin.ext (by dsimp; omega)⟩
      obtain ⟨iv, hv'⟩ : ∃ iv : Fin 3, v = ⟨6 + iv.val, by omega⟩ :=
        ⟨⟨v.val - 6, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hu', hv']; clear hu' hv'; fin_cases iu <;> fin_cases iv <;> simp [hR_no, G₁.irrefl, G₁.adj_comm]
    have hN_iff : ∀ (i : Fin 5) (w : Fin 9),
        G₁.Adj ⟨i.val + 1, by omega⟩ w ↔
          w.val = 0 ∨ w = (([(6, 7), (6, 8), (7, 8)] : List (Fin 9 × Fin 9)).getD (cs.getD i.val 0) (0, 0)).1 ∨
          w = (([(6, 7), (6, 8), (7, 8)] : List (Fin 9 × Fin 9)).getD (cs.getD i.val 0) (0, 0)).2 := by
      intro i w; fin_cases i; exact hc0 w; exact hc1 w; exact hc2 w; exact hc3 w; exact hc4 w
    have hadj_eq := match_mkAdj (n := 9) (d := 5) (by omega) G₁ h0₁ [] [(6, 7), (6, 8), (7, 8)] cs
      (by simp) (fun i => by fin_cases i <;> simp [cs, c0.isLt, c1.isLt, c2.isLt, c3.isLt, c4.isLt])
      (by simp) hR_iff hN_iff
    have hval := validFast_of_props (n := 9) (d := 5) (by omega) G₁ h0₁ hδ₁ hΔ₁ hem₁
      [6, 7, 8] [] [(6, 7), (6, 8), (7, 8)] cs (by simp) (by rfl) (by simp) hR_iff hN_iff
    exact supereulerian_of_adj_eq (by omega) G₁ _ hadj_eq (wit_9_5_e0 c0 c1 c2 c3 c4)
      (check_9_5_e0 c0 c1 c2 c3 c4 hval)
  · -- |E(R)| = 1
    have hcnt1 : cnt3 e01 e02 e12 = 1 := by
      have : cnt3 e01 e02 e12 ≤ 3 := by unfold cnt3; split_ifs <;> omega
      omega
    obtain ⟨p, hp_mem, hp_ok⟩ := List.any_eq_true.mp (canon3_edge1 e01 e02 e12 hcnt1)
    have hp_inj : Function.Injective (applyP3 p) := by
      have hall := List.all_eq_true.mp perms3_inj p hp_mem
      simp only [Bool.and_eq_true, bne_iff_ne] at hall
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [applyP3]
    let τ : Fin 3 ≃ Fin 3 := equivOfInj (applyP3 p) hp_inj
    let ρ : Fin 9 ≃ Fin 9 := extendPermR (n := 9) (d := 5) (r := 3) rfl τ
    apply simpleSupereulerian_of_equiv G₁ ρ
    let G₂ := G₁.comap ρ
    have htf₂ : ∀ a b c, G₂.Adj a b → G₂.Adj b c → ¬ G₂.Adj a c :=
      fun a b c h1 h2 h3 => htf₁ _ _ _ h1 h2 h3
    have h0₂ : ∀ u : Fin 9, 1 ≤ u.val ∧ u.val ≤ 5 ↔ G₂.Adj 0 u := by
      intro u
      have hρ0 : ρ 0 = 0 := by simp [ρ, extendPermR, equivOfInj]
      have hρ_le : ∀ x : Fin 9, x.val ≤ 5 → ρ x = x := fun x hx => by simp [ρ, extendPermR, equivOfInj, hx]
      have hρ_gt : ∀ x : Fin 9, 6 ≤ x.val → 6 ≤ (ρ x).val := fun x hx => by
        have hgt : ¬ x.val ≤ 5 := by omega
        simp only [ρ, extendPermR, equivOfInj, Equiv.ofBijective_apply, hgt, ↓reduceDIte]
        omega
      constructor
      · intro hu; rw [show G₂.Adj 0 u ↔ G₁.Adj (ρ 0) (ρ u) from Iff.rfl, hρ0, hρ_le u hu.2]; exact (h0₁ u).mp hu
      · intro hu; rw [show G₂.Adj 0 u ↔ G₁.Adj (ρ 0) (ρ u) from Iff.rfl, hρ0] at hu
        have h' := (h0₁ (ρ u)).mpr hu
        by_contra hno; by_cases hu0 : u.val = 0
        · have : u = 0 := Fin.ext hu0; subst this; rw [hρ0] at h'; omega
        · have := hρ_gt u (by omega); omega
    have hNdeg₂ : ∀ u : Fin 9, 1 ≤ u.val → u.val ≤ 5 → (Finset.univ.filter (G₂.Adj u)).card = 3 := by
      intro u hu1 hu5
      have hρu : ρ u = u := by simp [ρ, extendPermR, equivOfInj, hu5]
      exact (card_filter_comap G₁ ρ u).trans (hρu.symm ▸ hNdeg u hu1 hu5)
    have hR_adj : G₂.Adj 6 7 ∧ ¬ G₂.Adj 6 8 ∧ ¬ G₂.Adj 7 8 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp_ok
      have hadj3 : ∀ i j : Fin 3, G₁.Adj ⟨6 + i.val, by omega⟩ ⟨6 + j.val, by omega⟩ ↔
          adj3Of e01 e02 e12 i j = true := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [adj3Of, e01, e02, e12, G₁.irrefl, G₁.adj_comm]
      have hρR : ∀ i : Fin 3, ρ ⟨6 + i.val, by omega⟩ = ⟨6 + (applyP3 p i).val, by omega⟩ := by
        intro i; simp [ρ, extendPermR, equivOfInj, τ, show ¬ (6 + i.val ≤ 5) by omega]
      refine ⟨?_, ?_, ?_⟩
      · change G₁.Adj (ρ 6) (ρ 7)
        rw [show (6 : Fin 9) = ⟨6 + (0 : Fin 3).val, by omega⟩ from rfl,
            show (7 : Fin 9) = ⟨6 + (1 : Fin 3).val, by omega⟩ from rfl, hρR 0, hρR 1, hadj3, hp_ok.1.1]
      · change ¬ G₁.Adj (ρ 6) (ρ 8)
        rw [show (6 : Fin 9) = ⟨6 + (0 : Fin 3).val, by omega⟩ from rfl,
            show (8 : Fin 9) = ⟨6 + (2 : Fin 3).val, by omega⟩ from rfl, hρR 0, hρR 2, hadj3, hp_ok.1.2]
        exact Bool.false_ne_true
      · change ¬ G₁.Adj (ρ 7) (ρ 8)
        rw [show (7 : Fin 9) = ⟨6 + (1 : Fin 3).val, by omega⟩ from rfl,
            show (8 : Fin 9) = ⟨6 + (2 : Fin 3).val, by omega⟩ from rfl, hρR 1, hρR 2, hadj3, hp_ok.2]
        exact Bool.false_ne_true
    have hchoice : ∀ i : Fin 5, ∃ c : Fin 2,
        ∀ w : Fin 9, G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
          w.val = 0 ∨ w = (([(6, 8), (7, 8)] : List (Fin 9 × Fin 9)).getD c.val (0, 0)).1 ∨
          w = (([(6, 8), (7, 8)] : List (Fin 9 × Fin 9)).getD c.val (0, 0)).2 := by
      intro i
      obtain ⟨a, b, haR, hbR, hab, hnab, hiff⟩ :=
        exists_pair_choice G₂ htf₂ h0₂ hNdeg₂ (by omega) (by omega) ⟨i.val + 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
      have := a.isLt; have := b.isLt
      have : (a.val = 6 ∧ b.val = 7) ∨ (a.val = 6 ∧ b.val = 8) ∨ (a.val = 7 ∧ b.val = 8) := by omega
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hnab (by rw [show a = 6 from Fin.ext h1, show b = 7 from Fin.ext h2]; exact hR_adj.1)).elim
      · exact ⟨0, by rw [show a = 6 from Fin.ext h1, show b = 8 from Fin.ext h2] at hiff; exact hiff⟩
      · exact ⟨1, by rw [show a = 7 from Fin.ext h1, show b = 8 from Fin.ext h2] at hiff; exact hiff⟩
    obtain ⟨c0, hc0⟩ := hchoice 0; obtain ⟨c1, hc1⟩ := hchoice 1
    obtain ⟨c2, hc2⟩ := hchoice 2; obtain ⟨c3, hc3⟩ := hchoice 3
    obtain ⟨c4, hc4⟩ := hchoice 4
    let cs := [c0.val, c1.val, c2.val, c3.val, c4.val]
    have hR_iff : ∀ u v : Fin 9, 6 ≤ u.val → 6 ≤ v.val →
        (G₂.Adj u v ↔ ([(6, 7)] : List (Fin 9 × Fin 9)).any
          (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) := by
      intro u v hu hv
      obtain ⟨iu, hu'⟩ : ∃ iu : Fin 3, u = ⟨6 + iu.val, by omega⟩ :=
        ⟨⟨u.val - 6, by omega⟩, Fin.ext (by dsimp; omega)⟩
      obtain ⟨iv, hv'⟩ : ∃ iv : Fin 3, v = ⟨6 + iv.val, by omega⟩ :=
        ⟨⟨v.val - 6, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hu', hv']; clear hu' hv'; fin_cases iu <;> fin_cases iv <;> simp [hR_adj, G₂.irrefl, G₂.adj_comm]
    have hN_iff : ∀ (i : Fin 5) (w : Fin 9),
        G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
          w.val = 0 ∨ w = (([(6, 8), (7, 8)] : List (Fin 9 × Fin 9)).getD (cs.getD i.val 0) (0, 0)).1 ∨
          w = (([(6, 8), (7, 8)] : List (Fin 9 × Fin 9)).getD (cs.getD i.val 0) (0, 0)).2 := by
      intro i w; fin_cases i; exact hc0 w; exact hc1 w; exact hc2 w; exact hc3 w; exact hc4 w
    have hadj_eq := match_mkAdj (n := 9) (d := 5) (by omega) G₂ h0₂ [(6, 7)] [(6, 8), (7, 8)] cs
      (by simp) (fun i => by fin_cases i <;> simp [cs, c0.isLt, c1.isLt, c2.isLt, c3.isLt, c4.isLt])
      (by simp) hR_iff hN_iff
    have hval := validFast_of_props (n := 9) (d := 5) (by omega) G₂ h0₂
      (fun v => le_of_le_of_eq (hδ₁ (ρ v)) (card_filter_comap G₁ ρ v).symm)
      (fun v => le_of_eq_of_le (card_filter_comap G₁ ρ v) (hΔ₁ (ρ v)))
      (fun u v huv => (hem₁ (ρ u) (ρ v) huv).imp
        (fun h => (card_filter_comap G₁ ρ u).trans h) (fun h => (card_filter_comap G₁ ρ v).trans h))
      [6, 7, 8] [(6, 7)] [(6, 8), (7, 8)] cs (by simp) (by rfl) (by simp) hR_iff hN_iff
    exact supereulerian_of_adj_eq (by omega) G₂ _ hadj_eq (wit_9_5_e1 c0 c1 c2 c3 c4)
      (check_9_5_e1 c0 c1 c2 c3 c4 hval)

private lemma case_8_3 (G₁ : SimpleGraph (Fin 8))
    (htf₁ : ∀ a b c, G₁.Adj a b → G₁.Adj b c → ¬ G₁.Adj a c)
    (hδ₁ : ∀ v, 3 ≤ (Finset.univ.filter (G₁.Adj v)).card)
    (hΔ₁ : ∀ v, (Finset.univ.filter (G₁.Adj v)).card ≤ 3)
    (hem₁ : ∀ u v, G₁.Adj u v → (Finset.univ.filter (G₁.Adj u)).card = 3 ∨
      (Finset.univ.filter (G₁.Adj v)).card = 3)
    (h0₁ : ∀ u : Fin 8, 1 ≤ u.val ∧ u.val ≤ 3 ↔ G₁.Adj 0 u)
    (hNdeg : ∀ u : Fin 8, 1 ≤ u.val → u.val ≤ 3 → (Finset.univ.filter (G₁.Adj u)).card = 3)
    (hsum : (∑ i : Fin 4, (Finset.univ.filter (G₁.Adj ⟨4 + i.val, by omega⟩)).card) =
      (∑ i : Fin 4, (Finset.univ.filter (fun j : Fin 4 =>
        G₁.Adj ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩)).card) + 2 * 3) :
    SimpleSupereulerian G₁ := by
  let e01 := decide (G₁.Adj 4 5)
  let e02 := decide (G₁.Adj 4 6)
  let e03 := decide (G₁.Adj 4 7)
  let e12 := decide (G₁.Adj 5 6)
  let e13 := decide (G₁.Adj 5 7)
  let e23 := decide (G₁.Adj 6 7)
  have htf4 : tf4 e01 e02 e03 e12 e13 e23 = true := by
    unfold tf4 e01 e02 e03 e12 e13 e23
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · by_cases a : G₁.Adj 4 5 <;> by_cases b : G₁.Adj 4 6 <;> simp [a, b]; exact htf₁ 5 4 6 a.symm b
    · by_cases a : G₁.Adj 4 5 <;> by_cases b : G₁.Adj 4 7 <;> simp [a, b]; exact htf₁ 5 4 7 a.symm b
    · by_cases a : G₁.Adj 4 6 <;> by_cases b : G₁.Adj 4 7 <;> simp [a, b]; exact htf₁ 6 4 7 a.symm b
    · by_cases a : G₁.Adj 5 6 <;> by_cases b : G₁.Adj 5 7 <;> simp [a, b]; exact htf₁ 6 5 7 a.symm b
  have hsum12 : (∑ i : Fin 4, (Finset.univ.filter (G₁.Adj ⟨4 + i.val, by omega⟩)).card) = 12 := by
    have h3 : ∀ i : Fin 4, (Finset.univ.filter (G₁.Adj ⟨4 + i.val, by omega⟩)).card = 3 := by
      intro i; have := hδ₁ ⟨4 + i.val, by omega⟩; have := hΔ₁ ⟨4 + i.val, by omega⟩; omega
    simp [h3]
  have hsumR_cnt := sum_R4_cnt8 G₁
  change _ = 2 * cnt4 e01 e02 e03 e12 e13 e23 at hsumR_cnt
  have hcnt3 : cnt4 e01 e02 e03 e12 e13 e23 = 3 := by omega
  obtain ⟨p, hp_mem, hp_ok⟩ := List.any_eq_true.mp (canon4_edge23 e01 e02 e03 e12 e13 e23 htf4 (Or.inr hcnt3))
  have hp_inj : Function.Injective (applyP4 p) := by
    have hall := List.all_eq_true.mp perms4_inj p hp_mem
    simp only [Bool.and_eq_true, bne_iff_ne] at hall
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [applyP4]
  let τ : Fin 4 ≃ Fin 4 := equivOfInj (applyP4 p) hp_inj
  let ρ : Fin 8 ≃ Fin 8 := extendPermR (n := 8) (d := 3) (r := 4) rfl τ
  apply simpleSupereulerian_of_equiv G₁ ρ
  let G₂ := G₁.comap ρ
  have htf₂ : ∀ a b c, G₂.Adj a b → G₂.Adj b c → ¬ G₂.Adj a c :=
    fun a b c h1 h2 h3 => htf₁ _ _ _ h1 h2 h3
  have h0₂ : ∀ u : Fin 8, 1 ≤ u.val ∧ u.val ≤ 3 ↔ G₂.Adj 0 u := by
    intro u
    have hρ0 : ρ 0 = 0 := by simp [ρ, extendPermR, equivOfInj]
    have hρ_le : ∀ x : Fin 8, x.val ≤ 3 → ρ x = x := fun x hx => by simp [ρ, extendPermR, equivOfInj, hx]
    have hρ_gt : ∀ x : Fin 8, 4 ≤ x.val → 4 ≤ (ρ x).val := fun x hx => by
      have hgt : ¬ x.val ≤ 3 := by omega
      simp only [ρ, extendPermR, equivOfInj, Equiv.ofBijective_apply, hgt, ↓reduceDIte]
      omega
    constructor
    · intro hu; rw [show G₂.Adj 0 u ↔ G₁.Adj (ρ 0) (ρ u) from Iff.rfl, hρ0, hρ_le u hu.2]; exact (h0₁ u).mp hu
    · intro hu; rw [show G₂.Adj 0 u ↔ G₁.Adj (ρ 0) (ρ u) from Iff.rfl, hρ0] at hu
      have h' := (h0₁ (ρ u)).mpr hu
      by_contra hno; by_cases hu0 : u.val = 0
      · have : u = 0 := Fin.ext hu0; subst this; rw [hρ0] at h'; omega
      · have := hρ_gt u (by omega); omega
  have hNdeg₂ : ∀ u : Fin 8, 1 ≤ u.val → u.val ≤ 3 → (Finset.univ.filter (G₂.Adj u)).card = 3 := by
    intro u hu1 hu3
    have hρu : ρ u = u := by simp [ρ, extendPermR, equivOfInj, hu3]
    exact (card_filter_comap G₁ ρ u).trans (hρu.symm ▸ hNdeg u hu1 hu3)
  have hadj4 : ∀ i j : Fin 4, G₁.Adj ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩ ↔
      adj4Of e01 e02 e03 e12 e13 e23 i j = true := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [adj4Of, e01, e02, e03, e12, e13, e23, G₁.irrefl, G₁.adj_comm]
  have hρR : ∀ i : Fin 4, ρ ⟨4 + i.val, by omega⟩ = ⟨4 + (applyP4 p i).val, by omega⟩ := by
    intro i; simp [ρ, extendPermR, equivOfInj, τ, show ¬ (4 + i.val ≤ 3) by omega]
  have hG2R : ∀ i j : Fin 4, G₂.Adj ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩ ↔
      adj4Of e01 e02 e03 e12 e13 e23 (applyP4 p i) (applyP4 p j) = true := by
    intro i j
    change G₁.Adj (ρ ⟨4 + i.val, by omega⟩) (ρ ⟨4 + j.val, by omega⟩) ↔ _
    rw [hρR i, hρR j, hadj4]
  let g := fun i j => adj4Of e01 e02 e03 e12 e13 e23 (applyP4 p i) (applyP4 p j)
  have hcnt_g : (if g 0 1 then 1 else 0) + (if g 0 2 then 1 else 0) + (if g 0 3 then 1 else 0) +
      (if g 1 2 then 1 else 0) + (if g 1 3 then 1 else 0) + (if g 2 3 then 1 else 0) = 3 := by
    have h1 : (∑ i : Fin 4, (Finset.univ.filter (fun j : Fin 4 =>
        G₂.Adj ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩)).card) = 6 := by
      have hsum2 : (∑ i : Fin 4, (Finset.univ.filter (fun j : Fin 4 =>
          G₂.Adj ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩)).card) =
          ∑ i : Fin 4, (Finset.univ.filter (fun j : Fin 4 =>
            G₁.Adj ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩)).card := by
        refine Fintype.sum_equiv τ _ _ (fun i => ?_)
        refine Finset.card_bij (fun j _ => τ j) ?_ ?_ ?_
        · intro j hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have := (Finset.mem_filter.mp hj).2
          rw [hG2R] at this; exact (hadj4 (τ i) (τ j)).mpr this
        · intro a _ b _ hab; exact τ.injective hab
        · intro j hj
          refine ⟨τ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, τ.apply_symm_apply j⟩
          rw [hG2R]; have := (hadj4 (τ i) j).mp (Finset.mem_filter.mp hj).2
          have hτj : applyP4 p (τ.symm j) = j := τ.apply_symm_apply j
          rw [hτj]; exact this
      rw [hsum2, hsumR_cnt, hcnt3]
    have h2 : (∑ i : Fin 4, (Finset.univ.filter (fun j : Fin 4 =>
        G₂.Adj ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩)).card) =
        2 * ((if g 0 1 then 1 else 0) + (if g 0 2 then 1 else 0) + (if g 0 3 then 1 else 0) +
          (if g 1 2 then 1 else 0) + (if g 1 3 then 1 else 0) + (if g 2 3 then 1 else 0)) := by
      have hG2R' : ∀ i j : Fin 4, G₂.Adj ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩ ↔ g i j = true := hG2R
      rw [Fin.sum_univ_four]
      simp only [Finset.card_filter, Fin.sum_univ_four, hG2R']
      have hsym : ∀ i j : Fin 4, g j i = g i j := fun i j =>
        Bool.eq_iff_iff.mpr (by dsimp [g]; rw [← hadj4, ← hadj4, G₁.adj_comm])
      have hloop : ∀ i : Fin 4, g i i = false := fun i => by
        dsimp [g]; rw [Bool.eq_false_iff]; intro h; exact G₁.irrefl ((hadj4 _ _).mpr h)
      simp only [hloop, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add,
        hsym 0 1, hsym 0 2, hsym 0 3, hsym 1 2, hsym 1 3, hsym 2 3, ite_one_zero_toNat]
      ring
    omega
  simp only [Bool.or_eq_true] at hp_ok
  have hnot2k2 : is2K2 g = false := by
    by_contra h; rw [Bool.not_eq_false] at h
    unfold is2K2 at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2] at hcnt_g; simp at hcnt_g
  have hnotp3 : isP3K1 g = false := by
    by_contra h; rw [Bool.not_eq_false] at h
    unfold isP3K1 at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2] at hcnt_g; simp at hcnt_g
  have hcase3 : isK13 g = true ∨ isP4 g = true := by
    rcases hp_ok with ((h | h) | h) | h
    · rw [hnot2k2] at h; exact (Bool.false_ne_true h).elim
    · rw [hnotp3] at h; exact (Bool.false_ne_true h).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hcase3 with hk13 | hp4
  · -- (8, 3) K_{1,3}
    unfold isK13 at hk13; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk13
    have hR_spec : ¬ G₂.Adj 4 5 ∧ ¬ G₂.Adj 4 6 ∧ G₂.Adj 4 7 ∧
        ¬ G₂.Adj 5 6 ∧ G₂.Adj 5 7 ∧ G₂.Adj 6 7 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show (4 : Fin 8) = ⟨4 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (5 : Fin 8) = ⟨4 + (1 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [g, hk13.1.1.1.1.1]
      · rw [show (4 : Fin 8) = ⟨4 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (6 : Fin 8) = ⟨4 + (2 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [g, hk13.1.1.1.1.2]
      · rw [show (4 : Fin 8) = ⟨4 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (7 : Fin 8) = ⟨4 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact hk13.1.1.1.2
      · rw [show (5 : Fin 8) = ⟨4 + (1 : Fin 4).val, by omega⟩ from rfl,
            show (6 : Fin 8) = ⟨4 + (2 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [g, hk13.1.1.2]
      · rw [show (5 : Fin 8) = ⟨4 + (1 : Fin 4).val, by omega⟩ from rfl,
            show (7 : Fin 8) = ⟨4 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact hk13.1.2
      · rw [show (6 : Fin 8) = ⟨4 + (2 : Fin 4).val, by omega⟩ from rfl,
            show (7 : Fin 8) = ⟨4 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact hk13.2
    have hchoice : ∀ i : Fin 3, ∃ c : Fin 3,
        ∀ w : Fin 8, G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
          w.val = 0 ∨ w = (([(4, 5), (4, 6), (5, 6)] : List (Fin 8 × Fin 8)).getD c.val (0, 0)).1 ∨
          w = (([(4, 5), (4, 6), (5, 6)] : List (Fin 8 × Fin 8)).getD c.val (0, 0)).2 := by
      intro i
      obtain ⟨a, b, haR, hbR, hab, hnab, hiff⟩ :=
        exists_pair_choice G₂ htf₂ h0₂ hNdeg₂ (by omega) (by omega) ⟨i.val + 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
      have := a.isLt; have := b.isLt
      have : (a.val = 4 ∧ b.val = 5) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 4 ∧ b.val = 7) ∨
          (a.val = 5 ∧ b.val = 6) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 6 ∧ b.val = 7) := by omega
      rcases this with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact ⟨0, by rw [show a = 4 from Fin.ext h1, show b = 5 from Fin.ext h2] at hiff; exact hiff⟩
      · exact ⟨1, by rw [show a = 4 from Fin.ext h1, show b = 6 from Fin.ext h2] at hiff; exact hiff⟩
      · exact (hnab (by rw [show a = 4 from Fin.ext h1, show b = 7 from Fin.ext h2]; exact hR_spec.2.2.1)).elim
      · exact ⟨2, by rw [show a = 5 from Fin.ext h1, show b = 6 from Fin.ext h2] at hiff; exact hiff⟩
      · exact (hnab (by rw [show a = 5 from Fin.ext h1, show b = 7 from Fin.ext h2]; exact hR_spec.2.2.2.2.1)).elim
      · exact (hnab (by rw [show a = 6 from Fin.ext h1, show b = 7 from Fin.ext h2]; exact hR_spec.2.2.2.2.2)).elim
    obtain ⟨c0, hc0⟩ := hchoice 0; obtain ⟨c1, hc1⟩ := hchoice 1; obtain ⟨c2, hc2⟩ := hchoice 2
    let cs := [c0.val, c1.val, c2.val]
    have hR_iff : ∀ u v : Fin 8, 4 ≤ u.val → 4 ≤ v.val →
        (G₂.Adj u v ↔ ([(4, 7), (5, 7), (6, 7)] : List (Fin 8 × Fin 8)).any
          (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) := by
      intro u v hu hv
      obtain ⟨iu, hu'⟩ : ∃ iu : Fin 4, u = ⟨4 + iu.val, by omega⟩ :=
        ⟨⟨u.val - 4, by omega⟩, Fin.ext (by dsimp; omega)⟩
      obtain ⟨iv, hv'⟩ : ∃ iv : Fin 4, v = ⟨4 + iv.val, by omega⟩ :=
        ⟨⟨v.val - 4, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hu', hv']; clear hu' hv'; fin_cases iu <;> fin_cases iv <;> simp [hR_spec, G₂.irrefl, G₂.adj_comm]
    have hN_iff : ∀ (i : Fin 3) (w : Fin 8),
        G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
          w.val = 0 ∨ w = (([(4, 5), (4, 6), (5, 6)] : List (Fin 8 × Fin 8)).getD (cs.getD i.val 0) (0, 0)).1 ∨
          w = (([(4, 5), (4, 6), (5, 6)] : List (Fin 8 × Fin 8)).getD (cs.getD i.val 0) (0, 0)).2 := by
      intro i w; fin_cases i; exact hc0 w; exact hc1 w; exact hc2 w
    have hadj_eq := match_mkAdj (n := 8) (d := 3) (by omega) G₂ h0₂
      [(4, 7), (5, 7), (6, 7)] [(4, 5), (4, 6), (5, 6)] cs
      (by simp) (fun i => by fin_cases i <;> simp [cs, c0.isLt, c1.isLt, c2.isLt])
      (by simp) hR_iff hN_iff
    have hval := validFast_of_props (n := 8) (d := 3) (by omega) G₂ h0₂
      (fun v => le_of_le_of_eq (hδ₁ (ρ v)) (card_filter_comap G₁ ρ v).symm)
      (fun v => le_of_eq_of_le (card_filter_comap G₁ ρ v) (hΔ₁ (ρ v)))
      (fun u v huv => (hem₁ (ρ u) (ρ v) huv).imp
        (fun h => (card_filter_comap G₁ ρ u).trans h) (fun h => (card_filter_comap G₁ ρ v).trans h))
      [4, 5, 6, 7] [(4, 7), (5, 7), (6, 7)] [(4, 5), (4, 6), (5, 6)] cs
      (by simp) (by rfl) (by simp) hR_iff hN_iff
    exact supereulerian_of_adj_eq (by omega) G₂ _ hadj_eq (wit_8_3_k13 c0 c1 c2)
      (check_8_3_k13 c0 c1 c2 hval)
  · -- (8, 3) P_4
    unfold isP4 at hp4; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp4
    have hR_spec : G₂.Adj 4 5 ∧ ¬ G₂.Adj 4 6 ∧ ¬ G₂.Adj 4 7 ∧
        G₂.Adj 5 6 ∧ ¬ G₂.Adj 5 7 ∧ G₂.Adj 6 7 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show (4 : Fin 8) = ⟨4 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (5 : Fin 8) = ⟨4 + (1 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact hp4.1.1.1.1.1
      · rw [show (4 : Fin 8) = ⟨4 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (6 : Fin 8) = ⟨4 + (2 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [g, hp4.1.1.1.1.2]
      · rw [show (4 : Fin 8) = ⟨4 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (7 : Fin 8) = ⟨4 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [g, hp4.1.1.1.2]
      · rw [show (5 : Fin 8) = ⟨4 + (1 : Fin 4).val, by omega⟩ from rfl,
            show (6 : Fin 8) = ⟨4 + (2 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact hp4.1.1.2
      · rw [show (5 : Fin 8) = ⟨4 + (1 : Fin 4).val, by omega⟩ from rfl,
            show (7 : Fin 8) = ⟨4 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [g, hp4.1.2]
      · rw [show (6 : Fin 8) = ⟨4 + (2 : Fin 4).val, by omega⟩ from rfl,
            show (7 : Fin 8) = ⟨4 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact hp4.2
    have hchoice : ∀ i : Fin 3, ∃ c : Fin 3,
        ∀ w : Fin 8, G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
          w.val = 0 ∨ w = (([(4, 6), (5, 7), (4, 7)] : List (Fin 8 × Fin 8)).getD c.val (0, 0)).1 ∨
          w = (([(4, 6), (5, 7), (4, 7)] : List (Fin 8 × Fin 8)).getD c.val (0, 0)).2 := by
      intro i
      obtain ⟨a, b, haR, hbR, hab, hnab, hiff⟩ :=
        exists_pair_choice G₂ htf₂ h0₂ hNdeg₂ (by omega) (by omega) ⟨i.val + 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
      have := a.isLt; have := b.isLt
      have : (a.val = 4 ∧ b.val = 5) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 4 ∧ b.val = 7) ∨
          (a.val = 5 ∧ b.val = 6) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 6 ∧ b.val = 7) := by omega
      rcases this with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact (hnab (by rw [show a = 4 from Fin.ext h1, show b = 5 from Fin.ext h2]; exact hR_spec.1)).elim
      · exact ⟨0, by rw [show a = 4 from Fin.ext h1, show b = 6 from Fin.ext h2] at hiff; exact hiff⟩
      · exact ⟨2, by rw [show a = 4 from Fin.ext h1, show b = 7 from Fin.ext h2] at hiff; exact hiff⟩
      · exact (hnab (by rw [show a = 5 from Fin.ext h1, show b = 6 from Fin.ext h2]; exact hR_spec.2.2.2.1)).elim
      · exact ⟨1, by rw [show a = 5 from Fin.ext h1, show b = 7 from Fin.ext h2] at hiff; exact hiff⟩
      · exact (hnab (by rw [show a = 6 from Fin.ext h1, show b = 7 from Fin.ext h2]; exact hR_spec.2.2.2.2.2)).elim
    obtain ⟨c0, hc0⟩ := hchoice 0; obtain ⟨c1, hc1⟩ := hchoice 1; obtain ⟨c2, hc2⟩ := hchoice 2
    let cs := [c0.val, c1.val, c2.val]
    have hR_iff : ∀ u v : Fin 8, 4 ≤ u.val → 4 ≤ v.val →
        (G₂.Adj u v ↔ ([(4, 5), (5, 6), (6, 7)] : List (Fin 8 × Fin 8)).any
          (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) := by
      intro u v hu hv
      obtain ⟨iu, hu'⟩ : ∃ iu : Fin 4, u = ⟨4 + iu.val, by omega⟩ :=
        ⟨⟨u.val - 4, by omega⟩, Fin.ext (by dsimp; omega)⟩
      obtain ⟨iv, hv'⟩ : ∃ iv : Fin 4, v = ⟨4 + iv.val, by omega⟩ :=
        ⟨⟨v.val - 4, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hu', hv']; clear hu' hv'; fin_cases iu <;> fin_cases iv <;> simp [hR_spec, G₂.irrefl, G₂.adj_comm]
    have hN_iff : ∀ (i : Fin 3) (w : Fin 8),
        G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
          w.val = 0 ∨ w = (([(4, 6), (5, 7), (4, 7)] : List (Fin 8 × Fin 8)).getD (cs.getD i.val 0) (0, 0)).1 ∨
          w = (([(4, 6), (5, 7), (4, 7)] : List (Fin 8 × Fin 8)).getD (cs.getD i.val 0) (0, 0)).2 := by
      intro i w; fin_cases i; exact hc0 w; exact hc1 w; exact hc2 w
    have hadj_eq := match_mkAdj (n := 8) (d := 3) (by omega) G₂ h0₂
      [(4, 5), (5, 6), (6, 7)] [(4, 6), (5, 7), (4, 7)] cs
      (by simp) (fun i => by fin_cases i <;> simp [cs, c0.isLt, c1.isLt, c2.isLt])
      (by simp) hR_iff hN_iff
    have hval := validFast_of_props (n := 8) (d := 3) (by omega) G₂ h0₂
      (fun v => le_of_le_of_eq (hδ₁ (ρ v)) (card_filter_comap G₁ ρ v).symm)
      (fun v => le_of_eq_of_le (card_filter_comap G₁ ρ v) (hΔ₁ (ρ v)))
      (fun u v huv => (hem₁ (ρ u) (ρ v) huv).imp
        (fun h => (card_filter_comap G₁ ρ u).trans h) (fun h => (card_filter_comap G₁ ρ v).trans h))
      [4, 5, 6, 7] [(4, 5), (5, 6), (6, 7)] [(4, 6), (5, 7), (4, 7)] cs
      (by simp) (by rfl) (by simp) hR_iff hN_iff
    exact supereulerian_of_adj_eq (by omega) G₂ _ hadj_eq (wit_8_3_p4 c0 c1 c2)
      (check_8_3_p4 c0 c1 c2 hval)

private lemma case_9_4_2k2 (G₂ : SimpleGraph (Fin 9))
    (htf₂ : ∀ a b c, G₂.Adj a b → G₂.Adj b c → ¬ G₂.Adj a c)
    (hδ₂ : ∀ v, 3 ≤ (Finset.univ.filter (G₂.Adj v)).card)
    (hΔ₂ : ∀ v, (Finset.univ.filter (G₂.Adj v)).card ≤ 4)
    (hem₂ : ∀ u v, G₂.Adj u v → (Finset.univ.filter (G₂.Adj u)).card = 3 ∨
      (Finset.univ.filter (G₂.Adj v)).card = 3)
    (h0₂ : ∀ u : Fin 9, 1 ≤ u.val ∧ u.val ≤ 4 ↔ G₂.Adj 0 u)
    (hNdeg₂ : ∀ u : Fin 9, 1 ≤ u.val → u.val ≤ 4 → (Finset.univ.filter (G₂.Adj u)).card = 3)
    (hR_spec : G₂.Adj 5 6 ∧ ¬ G₂.Adj 5 7 ∧ ¬ G₂.Adj 5 8 ∧
      ¬ G₂.Adj 6 7 ∧ ¬ G₂.Adj 6 8 ∧ G₂.Adj 7 8) :
    SimpleSupereulerian G₂ := by
  have hchoice : ∀ i : Fin 4, ∃ c : Fin 4,
      ∀ w : Fin 9, G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
        w.val = 0 ∨ w = (([(5, 7), (5, 8), (6, 7), (6, 8)] : List (Fin 9 × Fin 9)).getD c.val (0, 0)).1 ∨
        w = (([(5, 7), (5, 8), (6, 7), (6, 8)] : List (Fin 9 × Fin 9)).getD c.val (0, 0)).2 := by
    intro i
    obtain ⟨a, b, haR, hbR, hab, hnab, hiff⟩ :=
      exists_pair_choice G₂ htf₂ h0₂ hNdeg₂ (by omega) (by omega) ⟨i.val + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega)
    have := a.isLt; have := b.isLt
    have : (a.val = 5 ∧ b.val = 6) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 5 ∧ b.val = 8) ∨
        (a.val = 6 ∧ b.val = 7) ∨ (a.val = 6 ∧ b.val = 8) ∨ (a.val = 7 ∧ b.val = 8) := by omega
    rcases this with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact (hnab (by rw [show a = 5 from Fin.ext h1, show b = 6 from Fin.ext h2]; exact hR_spec.1)).elim
    · exact ⟨0, by rw [show a = 5 from Fin.ext h1, show b = 7 from Fin.ext h2] at hiff; exact hiff⟩
    · exact ⟨1, by rw [show a = 5 from Fin.ext h1, show b = 8 from Fin.ext h2] at hiff; exact hiff⟩
    · exact ⟨2, by rw [show a = 6 from Fin.ext h1, show b = 7 from Fin.ext h2] at hiff; exact hiff⟩
    · exact ⟨3, by rw [show a = 6 from Fin.ext h1, show b = 8 from Fin.ext h2] at hiff; exact hiff⟩
    · exact (hnab (by rw [show a = 7 from Fin.ext h1, show b = 8 from Fin.ext h2]; exact hR_spec.2.2.2.2.2)).elim
  obtain ⟨c0, hc0⟩ := hchoice 0; obtain ⟨c1, hc1⟩ := hchoice 1
  obtain ⟨c2, hc2⟩ := hchoice 2; obtain ⟨c3, hc3⟩ := hchoice 3
  let cs := [c0.val, c1.val, c2.val, c3.val]
  have hR_iff : ∀ u v : Fin 9, 5 ≤ u.val → 5 ≤ v.val →
      (G₂.Adj u v ↔ ([(5, 6), (7, 8)] : List (Fin 9 × Fin 9)).any
        (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) := by
    intro u v hu hv
    obtain ⟨iu, hu'⟩ : ∃ iu : Fin 4, u = ⟨5 + iu.val, by omega⟩ :=
      ⟨⟨u.val - 5, by omega⟩, Fin.ext (by dsimp; omega)⟩
    obtain ⟨iv, hv'⟩ : ∃ iv : Fin 4, v = ⟨5 + iv.val, by omega⟩ :=
      ⟨⟨v.val - 5, by omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [hu', hv']; clear hu' hv'; fin_cases iu <;> fin_cases iv <;> simp [hR_spec, G₂.adj_comm]
  have hN_iff : ∀ (i : Fin 4) (w : Fin 9),
      G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
        w.val = 0 ∨ w = (([(5, 7), (5, 8), (6, 7), (6, 8)] : List (Fin 9 × Fin 9)).getD (cs.getD i.val 0) (0, 0)).1 ∨
        w = (([(5, 7), (5, 8), (6, 7), (6, 8)] : List (Fin 9 × Fin 9)).getD (cs.getD i.val 0) (0, 0)).2 := by
    intro i w; fin_cases i; exact hc0 w; exact hc1 w; exact hc2 w; exact hc3 w
  have hadj_eq := match_mkAdj (n := 9) (d := 4) (by omega) G₂ h0₂
    [(5, 6), (7, 8)] [(5, 7), (5, 8), (6, 7), (6, 8)] cs
    (by simp) (fun i => by fin_cases i <;> simp [cs, c0.isLt, c1.isLt, c2.isLt, c3.isLt])
    (by simp) hR_iff hN_iff
  have hval := validFast_of_props (n := 9) (d := 4) (by omega) G₂ h0₂ hδ₂ hΔ₂ hem₂
    [5, 6, 7, 8] [(5, 6), (7, 8)] [(5, 7), (5, 8), (6, 7), (6, 8)] cs
    (by simp) (by rfl) (by simp) hR_iff hN_iff
  exact supereulerian_of_adj_eq (by omega) G₂ _ hadj_eq (wit_9_4_2k2 c0 c1 c2 c3)
    (check_9_4_2k2 c0 c1 c2 c3 hval)

private lemma case_9_4_p3k1 (G₂ : SimpleGraph (Fin 9))
    (htf₂ : ∀ a b c, G₂.Adj a b → G₂.Adj b c → ¬ G₂.Adj a c)
    (hδ₂ : ∀ v, 3 ≤ (Finset.univ.filter (G₂.Adj v)).card)
    (hΔ₂ : ∀ v, (Finset.univ.filter (G₂.Adj v)).card ≤ 4)
    (hem₂ : ∀ u v, G₂.Adj u v → (Finset.univ.filter (G₂.Adj u)).card = 3 ∨
      (Finset.univ.filter (G₂.Adj v)).card = 3)
    (h0₂ : ∀ u : Fin 9, 1 ≤ u.val ∧ u.val ≤ 4 ↔ G₂.Adj 0 u)
    (hNdeg₂ : ∀ u : Fin 9, 1 ≤ u.val → u.val ≤ 4 → (Finset.univ.filter (G₂.Adj u)).card = 3)
    (hR_spec : G₂.Adj 5 6 ∧ ¬ G₂.Adj 5 7 ∧ ¬ G₂.Adj 5 8 ∧
      G₂.Adj 6 7 ∧ ¬ G₂.Adj 6 8 ∧ ¬ G₂.Adj 7 8) :
    SimpleSupereulerian G₂ := by
  have hchoice : ∀ i : Fin 4, ∃ c : Fin 4,
      ∀ w : Fin 9, G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
        w.val = 0 ∨ w = (([(5, 7), (5, 8), (6, 8), (7, 8)] : List (Fin 9 × Fin 9)).getD c.val (0, 0)).1 ∨
        w = (([(5, 7), (5, 8), (6, 8), (7, 8)] : List (Fin 9 × Fin 9)).getD c.val (0, 0)).2 := by
    intro i
    obtain ⟨a, b, haR, hbR, hab, hnab, hiff⟩ :=
      exists_pair_choice G₂ htf₂ h0₂ hNdeg₂ (by omega) (by omega) ⟨i.val + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega)
    have := a.isLt; have := b.isLt
    have : (a.val = 5 ∧ b.val = 6) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 5 ∧ b.val = 8) ∨
        (a.val = 6 ∧ b.val = 7) ∨ (a.val = 6 ∧ b.val = 8) ∨ (a.val = 7 ∧ b.val = 8) := by omega
    rcases this with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact (hnab (by rw [show a = 5 from Fin.ext h1, show b = 6 from Fin.ext h2]; exact hR_spec.1)).elim
    · exact ⟨0, by rw [show a = 5 from Fin.ext h1, show b = 7 from Fin.ext h2] at hiff; exact hiff⟩
    · exact ⟨1, by rw [show a = 5 from Fin.ext h1, show b = 8 from Fin.ext h2] at hiff; exact hiff⟩
    · exact (hnab (by rw [show a = 6 from Fin.ext h1, show b = 7 from Fin.ext h2]; exact hR_spec.2.2.2.1)).elim
    · exact ⟨2, by rw [show a = 6 from Fin.ext h1, show b = 8 from Fin.ext h2] at hiff; exact hiff⟩
    · exact ⟨3, by rw [show a = 7 from Fin.ext h1, show b = 8 from Fin.ext h2] at hiff; exact hiff⟩
  obtain ⟨c0, hc0⟩ := hchoice 0; obtain ⟨c1, hc1⟩ := hchoice 1
  obtain ⟨c2, hc2⟩ := hchoice 2; obtain ⟨c3, hc3⟩ := hchoice 3
  let cs := [c0.val, c1.val, c2.val, c3.val]
  have hR_iff : ∀ u v : Fin 9, 5 ≤ u.val → 5 ≤ v.val →
      (G₂.Adj u v ↔ ([(5, 6), (6, 7)] : List (Fin 9 × Fin 9)).any
        (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) := by
    intro u v hu hv
    obtain ⟨iu, hu'⟩ : ∃ iu : Fin 4, u = ⟨5 + iu.val, by omega⟩ :=
      ⟨⟨u.val - 5, by omega⟩, Fin.ext (by dsimp; omega)⟩
    obtain ⟨iv, hv'⟩ : ∃ iv : Fin 4, v = ⟨5 + iv.val, by omega⟩ :=
      ⟨⟨v.val - 5, by omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [hu', hv']; clear hu' hv'; fin_cases iu <;> fin_cases iv <;> simp [hR_spec, G₂.adj_comm]
  have hN_iff : ∀ (i : Fin 4) (w : Fin 9),
      G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
        w.val = 0 ∨ w = (([(5, 7), (5, 8), (6, 8), (7, 8)] : List (Fin 9 × Fin 9)).getD (cs.getD i.val 0) (0, 0)).1 ∨
        w = (([(5, 7), (5, 8), (6, 8), (7, 8)] : List (Fin 9 × Fin 9)).getD (cs.getD i.val 0) (0, 0)).2 := by
    intro i w; fin_cases i; exact hc0 w; exact hc1 w; exact hc2 w; exact hc3 w
  have hadj_eq := match_mkAdj (n := 9) (d := 4) (by omega) G₂ h0₂
    [(5, 6), (6, 7)] [(5, 7), (5, 8), (6, 8), (7, 8)] cs
    (by simp) (fun i => by fin_cases i <;> simp [cs, c0.isLt, c1.isLt, c2.isLt, c3.isLt])
    (by simp) hR_iff hN_iff
  have hval := validFast_of_props (n := 9) (d := 4) (by omega) G₂ h0₂ hδ₂ hΔ₂ hem₂
    [5, 6, 7, 8] [(5, 6), (6, 7)] [(5, 7), (5, 8), (6, 8), (7, 8)] cs
    (by simp) (by rfl) (by simp) hR_iff hN_iff
  exact supereulerian_of_adj_eq (by omega) G₂ _ hadj_eq (wit_9_4_p3k1 c0 c1 c2 c3)
    (check_9_4_p3k1 c0 c1 c2 c3 hval)

private lemma case_9_4_k13 (G₂ : SimpleGraph (Fin 9))
    (htf₂ : ∀ a b c, G₂.Adj a b → G₂.Adj b c → ¬ G₂.Adj a c)
    (hδ₂ : ∀ v, 3 ≤ (Finset.univ.filter (G₂.Adj v)).card)
    (hΔ₂ : ∀ v, (Finset.univ.filter (G₂.Adj v)).card ≤ 4)
    (hem₂ : ∀ u v, G₂.Adj u v → (Finset.univ.filter (G₂.Adj u)).card = 3 ∨
      (Finset.univ.filter (G₂.Adj v)).card = 3)
    (h0₂ : ∀ u : Fin 9, 1 ≤ u.val ∧ u.val ≤ 4 ↔ G₂.Adj 0 u)
    (hNdeg₂ : ∀ u : Fin 9, 1 ≤ u.val → u.val ≤ 4 → (Finset.univ.filter (G₂.Adj u)).card = 3)
    (hR_spec : ¬ G₂.Adj 5 6 ∧ ¬ G₂.Adj 5 7 ∧ G₂.Adj 5 8 ∧
      ¬ G₂.Adj 6 7 ∧ G₂.Adj 6 8 ∧ G₂.Adj 7 8) :
    SimpleSupereulerian G₂ := by
  have hchoice : ∀ i : Fin 4, ∃ c : Fin 3,
      ∀ w : Fin 9, G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
        w.val = 0 ∨ w = (([(5, 6), (5, 7), (6, 7)] : List (Fin 9 × Fin 9)).getD c.val (0, 0)).1 ∨
        w = (([(5, 6), (5, 7), (6, 7)] : List (Fin 9 × Fin 9)).getD c.val (0, 0)).2 := by
    intro i
    obtain ⟨a, b, haR, hbR, hab, hnab, hiff⟩ :=
      exists_pair_choice G₂ htf₂ h0₂ hNdeg₂ (by omega) (by omega) ⟨i.val + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega)
    have := a.isLt; have := b.isLt
    have : (a.val = 5 ∧ b.val = 6) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 5 ∧ b.val = 8) ∨
        (a.val = 6 ∧ b.val = 7) ∨ (a.val = 6 ∧ b.val = 8) ∨ (a.val = 7 ∧ b.val = 8) := by omega
    rcases this with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨0, by rw [show a = 5 from Fin.ext h1, show b = 6 from Fin.ext h2] at hiff; exact hiff⟩
    · exact ⟨1, by rw [show a = 5 from Fin.ext h1, show b = 7 from Fin.ext h2] at hiff; exact hiff⟩
    · exact (hnab (by rw [show a = 5 from Fin.ext h1, show b = 8 from Fin.ext h2]; exact hR_spec.2.2.1)).elim
    · exact ⟨2, by rw [show a = 6 from Fin.ext h1, show b = 7 from Fin.ext h2] at hiff; exact hiff⟩
    · exact (hnab (by rw [show a = 6 from Fin.ext h1, show b = 8 from Fin.ext h2]; exact hR_spec.2.2.2.2.1)).elim
    · exact (hnab (by rw [show a = 7 from Fin.ext h1, show b = 8 from Fin.ext h2]; exact hR_spec.2.2.2.2.2)).elim
  obtain ⟨c0, hc0⟩ := hchoice 0; obtain ⟨c1, hc1⟩ := hchoice 1
  obtain ⟨c2, hc2⟩ := hchoice 2; obtain ⟨c3, hc3⟩ := hchoice 3
  let cs := [c0.val, c1.val, c2.val, c3.val]
  have hR_iff : ∀ u v : Fin 9, 5 ≤ u.val → 5 ≤ v.val →
      (G₂.Adj u v ↔ ([(5, 8), (6, 8), (7, 8)] : List (Fin 9 × Fin 9)).any
        (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) := by
    intro u v hu hv
    obtain ⟨iu, hu'⟩ : ∃ iu : Fin 4, u = ⟨5 + iu.val, by omega⟩ :=
      ⟨⟨u.val - 5, by omega⟩, Fin.ext (by dsimp; omega)⟩
    obtain ⟨iv, hv'⟩ : ∃ iv : Fin 4, v = ⟨5 + iv.val, by omega⟩ :=
      ⟨⟨v.val - 5, by omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [hu', hv']; clear hu' hv'; fin_cases iu <;> fin_cases iv <;> simp [hR_spec, G₂.adj_comm]
  have hN_iff : ∀ (i : Fin 4) (w : Fin 9),
      G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
        w.val = 0 ∨ w = (([(5, 6), (5, 7), (6, 7)] : List (Fin 9 × Fin 9)).getD (cs.getD i.val 0) (0, 0)).1 ∨
        w = (([(5, 6), (5, 7), (6, 7)] : List (Fin 9 × Fin 9)).getD (cs.getD i.val 0) (0, 0)).2 := by
    intro i w; fin_cases i; exact hc0 w; exact hc1 w; exact hc2 w; exact hc3 w
  have hadj_eq := match_mkAdj (n := 9) (d := 4) (by omega) G₂ h0₂
    [(5, 8), (6, 8), (7, 8)] [(5, 6), (5, 7), (6, 7)] cs
    (by simp) (fun i => by fin_cases i <;> simp [cs, c0.isLt, c1.isLt, c2.isLt, c3.isLt])
    (by simp) hR_iff hN_iff
  have hval := validFast_of_props (n := 9) (d := 4) (by omega) G₂ h0₂ hδ₂ hΔ₂ hem₂
    [5, 6, 7, 8] [(5, 8), (6, 8), (7, 8)] [(5, 6), (5, 7), (6, 7)] cs
    (by simp) (by rfl) (by simp) hR_iff hN_iff
  exact supereulerian_of_adj_eq (by omega) G₂ _ hadj_eq (wit_9_4_k13 c0 c1 c2 c3)
    (check_9_4_k13 c0 c1 c2 c3 hval)

private lemma case_9_4_p4 (G₂ : SimpleGraph (Fin 9))
    (htf₂ : ∀ a b c, G₂.Adj a b → G₂.Adj b c → ¬ G₂.Adj a c)
    (hδ₂ : ∀ v, 3 ≤ (Finset.univ.filter (G₂.Adj v)).card)
    (hΔ₂ : ∀ v, (Finset.univ.filter (G₂.Adj v)).card ≤ 4)
    (hem₂ : ∀ u v, G₂.Adj u v → (Finset.univ.filter (G₂.Adj u)).card = 3 ∨
      (Finset.univ.filter (G₂.Adj v)).card = 3)
    (h0₂ : ∀ u : Fin 9, 1 ≤ u.val ∧ u.val ≤ 4 ↔ G₂.Adj 0 u)
    (hNdeg₂ : ∀ u : Fin 9, 1 ≤ u.val → u.val ≤ 4 → (Finset.univ.filter (G₂.Adj u)).card = 3)
    (hR_spec : G₂.Adj 5 6 ∧ ¬ G₂.Adj 5 7 ∧ ¬ G₂.Adj 5 8 ∧
      G₂.Adj 6 7 ∧ ¬ G₂.Adj 6 8 ∧ G₂.Adj 7 8) :
    SimpleSupereulerian G₂ := by
  have hchoice : ∀ i : Fin 4, ∃ c : Fin 3,
      ∀ w : Fin 9, G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
        w.val = 0 ∨ w = (([(5, 7), (6, 8), (5, 8)] : List (Fin 9 × Fin 9)).getD c.val (0, 0)).1 ∨
        w = (([(5, 7), (6, 8), (5, 8)] : List (Fin 9 × Fin 9)).getD c.val (0, 0)).2 := by
    intro i
    obtain ⟨a, b, haR, hbR, hab, hnab, hiff⟩ :=
      exists_pair_choice G₂ htf₂ h0₂ hNdeg₂ (by omega) (by omega) ⟨i.val + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega)
    have := a.isLt; have := b.isLt
    have : (a.val = 5 ∧ b.val = 6) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 5 ∧ b.val = 8) ∨
        (a.val = 6 ∧ b.val = 7) ∨ (a.val = 6 ∧ b.val = 8) ∨ (a.val = 7 ∧ b.val = 8) := by omega
    rcases this with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact (hnab (by rw [show a = 5 from Fin.ext h1, show b = 6 from Fin.ext h2]; exact hR_spec.1)).elim
    · exact ⟨0, by rw [show a = 5 from Fin.ext h1, show b = 7 from Fin.ext h2] at hiff; exact hiff⟩
    · exact ⟨2, by rw [show a = 5 from Fin.ext h1, show b = 8 from Fin.ext h2] at hiff; exact hiff⟩
    · exact (hnab (by rw [show a = 6 from Fin.ext h1, show b = 7 from Fin.ext h2]; exact hR_spec.2.2.2.1)).elim
    · exact ⟨1, by rw [show a = 6 from Fin.ext h1, show b = 8 from Fin.ext h2] at hiff; exact hiff⟩
    · exact (hnab (by rw [show a = 7 from Fin.ext h1, show b = 8 from Fin.ext h2]; exact hR_spec.2.2.2.2.2)).elim
  obtain ⟨c0, hc0⟩ := hchoice 0; obtain ⟨c1, hc1⟩ := hchoice 1
  obtain ⟨c2, hc2⟩ := hchoice 2; obtain ⟨c3, hc3⟩ := hchoice 3
  let cs := [c0.val, c1.val, c2.val, c3.val]
  have hR_iff : ∀ u v : Fin 9, 5 ≤ u.val → 5 ≤ v.val →
      (G₂.Adj u v ↔ ([(5, 6), (6, 7), (7, 8)] : List (Fin 9 × Fin 9)).any
        (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) := by
    intro u v hu hv
    obtain ⟨iu, hu'⟩ : ∃ iu : Fin 4, u = ⟨5 + iu.val, by omega⟩ :=
      ⟨⟨u.val - 5, by omega⟩, Fin.ext (by dsimp; omega)⟩
    obtain ⟨iv, hv'⟩ : ∃ iv : Fin 4, v = ⟨5 + iv.val, by omega⟩ :=
      ⟨⟨v.val - 5, by omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [hu', hv']; clear hu' hv'; fin_cases iu <;> fin_cases iv <;> simp [hR_spec, G₂.adj_comm]
  have hN_iff : ∀ (i : Fin 4) (w : Fin 9),
      G₂.Adj ⟨i.val + 1, by omega⟩ w ↔
        w.val = 0 ∨ w = (([(5, 7), (6, 8), (5, 8)] : List (Fin 9 × Fin 9)).getD (cs.getD i.val 0) (0, 0)).1 ∨
        w = (([(5, 7), (6, 8), (5, 8)] : List (Fin 9 × Fin 9)).getD (cs.getD i.val 0) (0, 0)).2 := by
    intro i w; fin_cases i; exact hc0 w; exact hc1 w; exact hc2 w; exact hc3 w
  have hadj_eq := match_mkAdj (n := 9) (d := 4) (by omega) G₂ h0₂
    [(5, 6), (6, 7), (7, 8)] [(5, 7), (6, 8), (5, 8)] cs
    (by simp) (fun i => by fin_cases i <;> simp [cs, c0.isLt, c1.isLt, c2.isLt, c3.isLt])
    (by simp) hR_iff hN_iff
  have hval := validFast_of_props (n := 9) (d := 4) (by omega) G₂ h0₂ hδ₂ hΔ₂ hem₂
    [5, 6, 7, 8] [(5, 6), (6, 7), (7, 8)] [(5, 7), (6, 8), (5, 8)] cs
    (by simp) (by rfl) (by simp) hR_iff hN_iff
  exact supereulerian_of_adj_eq (by omega) G₂ _ hadj_eq (wit_9_4_p4 c0 c1 c2 c3)
    (check_9_4_p4 c0 c1 c2 c3 hval)

private lemma case_9_4 (G₁ : SimpleGraph (Fin 9))
    (htf₁ : ∀ a b c, G₁.Adj a b → G₁.Adj b c → ¬ G₁.Adj a c)
    (hδ₁ : ∀ v, 3 ≤ (Finset.univ.filter (G₁.Adj v)).card)
    (hΔ₁ : ∀ v, (Finset.univ.filter (G₁.Adj v)).card ≤ 4)
    (hem₁ : ∀ u v, G₁.Adj u v → (Finset.univ.filter (G₁.Adj u)).card = 3 ∨
      (Finset.univ.filter (G₁.Adj v)).card = 3)
    (h0₁ : ∀ u : Fin 9, 1 ≤ u.val ∧ u.val ≤ 4 ↔ G₁.Adj 0 u)
    (hNdeg : ∀ u : Fin 9, 1 ≤ u.val → u.val ≤ 4 → (Finset.univ.filter (G₁.Adj u)).card = 3)
    (hsum : (∑ i : Fin 4, (Finset.univ.filter (G₁.Adj ⟨5 + i.val, by omega⟩)).card) =
      (∑ i : Fin 4, (Finset.univ.filter (fun j : Fin 4 =>
        G₁.Adj ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩)).card) + 2 * 4) :
    SimpleSupereulerian G₁ := by
  let e01 := decide (G₁.Adj 5 6)
  let e02 := decide (G₁.Adj 5 7)
  let e03 := decide (G₁.Adj 5 8)
  let e12 := decide (G₁.Adj 6 7)
  let e13 := decide (G₁.Adj 6 8)
  let e23 := decide (G₁.Adj 7 8)
  have htf4 : tf4 e01 e02 e03 e12 e13 e23 = true := by
    unfold tf4 e01 e02 e03 e12 e13 e23
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · by_cases a : G₁.Adj 5 6 <;> by_cases b : G₁.Adj 5 7 <;> simp [a, b]; exact htf₁ 6 5 7 a.symm b
    · by_cases a : G₁.Adj 5 6 <;> by_cases b : G₁.Adj 5 8 <;> simp [a, b]; exact htf₁ 6 5 8 a.symm b
    · by_cases a : G₁.Adj 5 7 <;> by_cases b : G₁.Adj 5 8 <;> simp [a, b]; exact htf₁ 7 5 8 a.symm b
    · by_cases a : G₁.Adj 6 7 <;> by_cases b : G₁.Adj 6 8 <;> simp [a, b]; exact htf₁ 7 6 8 a.symm b
  have hge12 : 12 ≤ ∑ i : Fin 4, (Finset.univ.filter (G₁.Adj ⟨5 + i.val, by omega⟩)).card := by
    calc 12 = ∑ _i : Fin 4, 3 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hδ₁ _)
  have hle16 : ∑ i : Fin 4, (Finset.univ.filter (G₁.Adj ⟨5 + i.val, by omega⟩)).card ≤ 16 := by
    calc _ ≤ ∑ _i : Fin 4, 4 := Finset.sum_le_sum (fun i _ => hΔ₁ _)
      _ = 16 := by simp
  have hsumR_cnt := sum_R4_cnt9 G₁
  change _ = 2 * cnt4 e01 e02 e03 e12 e13 e23 at hsumR_cnt
  have hcnt_ne4 : cnt4 e01 e02 e03 e12 e13 e23 ≠ 4 := by
    intro h4
    have hsum16 : ∑ i : Fin 4, (Finset.univ.filter (G₁.Adj ⟨5 + i.val, by omega⟩)).card = 16 := by omega
    have hall4 : ∀ i : Fin 4, (Finset.univ.filter (G₁.Adj ⟨5 + i.val, by omega⟩)).card = 4 := by
      intro i
      by_contra hne4
      have hlt4 : (Finset.univ.filter (G₁.Adj ⟨5 + i.val, by omega⟩)).card ≤ 3 := by
        have := hΔ₁ ⟨5 + i.val, by omega⟩; omega
      have hlt_sum : ∑ j : Fin 4, (Finset.univ.filter (G₁.Adj ⟨5 + j.val, by omega⟩)).card < 16 := by
        calc ∑ j : Fin 4, (Finset.univ.filter (G₁.Adj ⟨5 + j.val, by omega⟩)).card
            < ∑ _j : Fin 4, 4 := Finset.sum_lt_sum (fun j _ => hΔ₁ _) ⟨i, Finset.mem_univ i, by omega⟩
          _ = 16 := by simp
      omega
    have hex : G₁.Adj 5 6 ∨ G₁.Adj 5 7 ∨ G₁.Adj 5 8 ∨ G₁.Adj 6 7 ∨ G₁.Adj 6 8 ∨ G₁.Adj 7 8 := by
      by_contra hno
      push Not at hno
      simp [cnt4, e01, e02, e03, e12, e13, e23, hno] at h4
    have h5 : (Finset.univ.filter (G₁.Adj 5)).card = 4 := hall4 0
    have h6 : (Finset.univ.filter (G₁.Adj 6)).card = 4 := hall4 1
    have h7 : (Finset.univ.filter (G₁.Adj 7)).card = 4 := hall4 2
    have h8 : (Finset.univ.filter (G₁.Adj 8)).card = 4 := hall4 3
    rcases hex with h | h | h | h | h | h
    · rcases hem₁ 5 6 h with h3 | h3 <;> omega
    · rcases hem₁ 5 7 h with h3 | h3 <;> omega
    · rcases hem₁ 5 8 h with h3 | h3 <;> omega
    · rcases hem₁ 6 7 h with h3 | h3 <;> omega
    · rcases hem₁ 6 8 h with h3 | h3 <;> omega
    · rcases hem₁ 7 8 h with h3 | h3 <;> omega
  have hcnt23 : cnt4 e01 e02 e03 e12 e13 e23 = 2 ∨ cnt4 e01 e02 e03 e12 e13 e23 = 3 := by omega
  obtain ⟨p, hp_mem, hp_ok⟩ := List.any_eq_true.mp (canon4_edge23 e01 e02 e03 e12 e13 e23 htf4 hcnt23)
  have hp_inj : Function.Injective (applyP4 p) := by
    have hall := List.all_eq_true.mp perms4_inj p hp_mem
    simp only [Bool.and_eq_true, bne_iff_ne] at hall
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [applyP4]
  let τ : Fin 4 ≃ Fin 4 := equivOfInj (applyP4 p) hp_inj
  let ρ : Fin 9 ≃ Fin 9 := extendPermR (n := 9) (d := 4) (r := 4) rfl τ
  apply simpleSupereulerian_of_equiv G₁ ρ
  let G₂ := G₁.comap ρ
  have htf₂ : ∀ a b c, G₂.Adj a b → G₂.Adj b c → ¬ G₂.Adj a c :=
    fun a b c h1 h2 h3 => htf₁ _ _ _ h1 h2 h3
  have h0₂ : ∀ u : Fin 9, 1 ≤ u.val ∧ u.val ≤ 4 ↔ G₂.Adj 0 u := by
    intro u
    have hρ0 : ρ 0 = 0 := by simp [ρ, extendPermR, equivOfInj]
    have hρ_le : ∀ x : Fin 9, x.val ≤ 4 → ρ x = x := fun x hx => by simp [ρ, extendPermR, equivOfInj, hx]
    have hρ_gt : ∀ x : Fin 9, 5 ≤ x.val → 5 ≤ (ρ x).val := fun x hx => by
      have hgt : ¬ x.val ≤ 4 := by omega
      simp only [ρ, extendPermR, equivOfInj, Equiv.ofBijective_apply, hgt, ↓reduceDIte]
      omega
    constructor
    · intro hu; rw [show G₂.Adj 0 u ↔ G₁.Adj (ρ 0) (ρ u) from Iff.rfl, hρ0, hρ_le u hu.2]; exact (h0₁ u).mp hu
    · intro hu; rw [show G₂.Adj 0 u ↔ G₁.Adj (ρ 0) (ρ u) from Iff.rfl, hρ0] at hu
      have h' := (h0₁ (ρ u)).mpr hu
      by_contra hno; by_cases hu0 : u.val = 0
      · have : u = 0 := Fin.ext hu0; subst this; rw [hρ0] at h'; omega
      · have := hρ_gt u (by omega); omega
  have hNdeg₂ : ∀ u : Fin 9, 1 ≤ u.val → u.val ≤ 4 → (Finset.univ.filter (G₂.Adj u)).card = 3 := by
    intro u hu1 hu4
    have hρu : ρ u = u := by simp [ρ, extendPermR, equivOfInj, hu4]
    exact (card_filter_comap G₁ ρ u).trans (hρu.symm ▸ hNdeg u hu1 hu4)
  have hadj4 : ∀ i j : Fin 4, G₁.Adj ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ ↔
      adj4Of e01 e02 e03 e12 e13 e23 i j = true := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [adj4Of, e01, e02, e03, e12, e13, e23, G₁.irrefl, G₁.adj_comm]
  have hρR : ∀ i : Fin 4, ρ ⟨5 + i.val, by omega⟩ = ⟨5 + (applyP4 p i).val, by omega⟩ := by
    intro i; simp [ρ, extendPermR, equivOfInj, τ, show ¬ (5 + i.val ≤ 4) by omega]
  have hG2R : ∀ i j : Fin 4, G₂.Adj ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ ↔
      adj4Of e01 e02 e03 e12 e13 e23 (applyP4 p i) (applyP4 p j) = true := by
    intro i j
    change G₁.Adj (ρ ⟨5 + i.val, by omega⟩) (ρ ⟨5 + j.val, by omega⟩) ↔ _
    rw [hρR i, hρR j, hadj4]
  simp only [Bool.or_eq_true] at hp_ok
  rcases hp_ok with ((h2k2 | hp3k1) | hk13) | hp4
  · -- (9, 4) 2 K_2
    unfold is2K2 at h2k2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2k2
    have hR_spec : G₂.Adj 5 6 ∧ ¬ G₂.Adj 5 7 ∧ ¬ G₂.Adj 5 8 ∧
        ¬ G₂.Adj 6 7 ∧ ¬ G₂.Adj 6 8 ∧ G₂.Adj 7 8 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show (5 : Fin 9) = ⟨5 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (6 : Fin 9) = ⟨5 + (1 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact h2k2.1.1.1.1.1
      · rw [show (5 : Fin 9) = ⟨5 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (7 : Fin 9) = ⟨5 + (2 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [h2k2.1.1.1.1.2]
      · rw [show (5 : Fin 9) = ⟨5 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (8 : Fin 9) = ⟨5 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [h2k2.1.1.1.2]
      · rw [show (6 : Fin 9) = ⟨5 + (1 : Fin 4).val, by omega⟩ from rfl,
            show (7 : Fin 9) = ⟨5 + (2 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [h2k2.1.1.2]
      · rw [show (6 : Fin 9) = ⟨5 + (1 : Fin 4).val, by omega⟩ from rfl,
            show (8 : Fin 9) = ⟨5 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [h2k2.1.2]
      · rw [show (7 : Fin 9) = ⟨5 + (2 : Fin 4).val, by omega⟩ from rfl,
            show (8 : Fin 9) = ⟨5 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact h2k2.2
    exact case_9_4_2k2 G₂ htf₂
      (fun v => le_of_le_of_eq (hδ₁ (ρ v)) (card_filter_comap G₁ ρ v).symm)
      (fun v => le_of_eq_of_le (card_filter_comap G₁ ρ v) (hΔ₁ (ρ v)))
      (fun u v huv => (hem₁ (ρ u) (ρ v) huv).imp
        (fun h => (card_filter_comap G₁ ρ u).trans h) (fun h => (card_filter_comap G₁ ρ v).trans h))
      h0₂ (fun u hu1 hu4 => card_filter_eq_dec.trans (hNdeg₂ u hu1 hu4)) hR_spec
  · -- (9, 4) P_3 + K_1
    unfold isP3K1 at hp3k1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp3k1
    have hR_spec : G₂.Adj 5 6 ∧ ¬ G₂.Adj 5 7 ∧ ¬ G₂.Adj 5 8 ∧
        G₂.Adj 6 7 ∧ ¬ G₂.Adj 6 8 ∧ ¬ G₂.Adj 7 8 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show (5 : Fin 9) = ⟨5 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (6 : Fin 9) = ⟨5 + (1 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact hp3k1.1.1.1.1.1
      · rw [show (5 : Fin 9) = ⟨5 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (7 : Fin 9) = ⟨5 + (2 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [hp3k1.1.1.1.1.2]
      · rw [show (5 : Fin 9) = ⟨5 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (8 : Fin 9) = ⟨5 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [hp3k1.1.1.1.2]
      · rw [show (6 : Fin 9) = ⟨5 + (1 : Fin 4).val, by omega⟩ from rfl,
            show (7 : Fin 9) = ⟨5 + (2 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact hp3k1.1.1.2
      · rw [show (6 : Fin 9) = ⟨5 + (1 : Fin 4).val, by omega⟩ from rfl,
            show (8 : Fin 9) = ⟨5 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [hp3k1.1.2]
      · rw [show (7 : Fin 9) = ⟨5 + (2 : Fin 4).val, by omega⟩ from rfl,
            show (8 : Fin 9) = ⟨5 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [hp3k1.2]
    exact case_9_4_p3k1 G₂ htf₂
      (fun v => le_of_le_of_eq (hδ₁ (ρ v)) (card_filter_comap G₁ ρ v).symm)
      (fun v => le_of_eq_of_le (card_filter_comap G₁ ρ v) (hΔ₁ (ρ v)))
      (fun u v huv => (hem₁ (ρ u) (ρ v) huv).imp
        (fun h => (card_filter_comap G₁ ρ u).trans h) (fun h => (card_filter_comap G₁ ρ v).trans h))
      h0₂ (fun u hu1 hu4 => card_filter_eq_dec.trans (hNdeg₂ u hu1 hu4)) hR_spec
  · -- (9, 4) K_{1,3}
    unfold isK13 at hk13; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk13
    have hR_spec : ¬ G₂.Adj 5 6 ∧ ¬ G₂.Adj 5 7 ∧ G₂.Adj 5 8 ∧
        ¬ G₂.Adj 6 7 ∧ G₂.Adj 6 8 ∧ G₂.Adj 7 8 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show (5 : Fin 9) = ⟨5 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (6 : Fin 9) = ⟨5 + (1 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [hk13.1.1.1.1.1]
      · rw [show (5 : Fin 9) = ⟨5 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (7 : Fin 9) = ⟨5 + (2 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [hk13.1.1.1.1.2]
      · rw [show (5 : Fin 9) = ⟨5 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (8 : Fin 9) = ⟨5 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact hk13.1.1.1.2
      · rw [show (6 : Fin 9) = ⟨5 + (1 : Fin 4).val, by omega⟩ from rfl,
            show (7 : Fin 9) = ⟨5 + (2 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [hk13.1.1.2]
      · rw [show (6 : Fin 9) = ⟨5 + (1 : Fin 4).val, by omega⟩ from rfl,
            show (8 : Fin 9) = ⟨5 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact hk13.1.2
      · rw [show (7 : Fin 9) = ⟨5 + (2 : Fin 4).val, by omega⟩ from rfl,
            show (8 : Fin 9) = ⟨5 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact hk13.2
    exact case_9_4_k13 G₂ htf₂
      (fun v => le_of_le_of_eq (hδ₁ (ρ v)) (card_filter_comap G₁ ρ v).symm)
      (fun v => le_of_eq_of_le (card_filter_comap G₁ ρ v) (hΔ₁ (ρ v)))
      (fun u v huv => (hem₁ (ρ u) (ρ v) huv).imp
        (fun h => (card_filter_comap G₁ ρ u).trans h) (fun h => (card_filter_comap G₁ ρ v).trans h))
      h0₂ (fun u hu1 hu4 => card_filter_eq_dec.trans (hNdeg₂ u hu1 hu4)) hR_spec
  · -- (9, 4) P_4
    unfold isP4 at hp4; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp4
    have hR_spec : G₂.Adj 5 6 ∧ ¬ G₂.Adj 5 7 ∧ ¬ G₂.Adj 5 8 ∧
        G₂.Adj 6 7 ∧ ¬ G₂.Adj 6 8 ∧ G₂.Adj 7 8 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show (5 : Fin 9) = ⟨5 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (6 : Fin 9) = ⟨5 + (1 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact hp4.1.1.1.1.1
      · rw [show (5 : Fin 9) = ⟨5 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (7 : Fin 9) = ⟨5 + (2 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [hp4.1.1.1.1.2]
      · rw [show (5 : Fin 9) = ⟨5 + (0 : Fin 4).val, by omega⟩ from rfl,
            show (8 : Fin 9) = ⟨5 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [hp4.1.1.1.2]
      · rw [show (6 : Fin 9) = ⟨5 + (1 : Fin 4).val, by omega⟩ from rfl,
            show (7 : Fin 9) = ⟨5 + (2 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact hp4.1.1.2
      · rw [show (6 : Fin 9) = ⟨5 + (1 : Fin 4).val, by omega⟩ from rfl,
            show (8 : Fin 9) = ⟨5 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; simp [hp4.1.2]
      · rw [show (7 : Fin 9) = ⟨5 + (2 : Fin 4).val, by omega⟩ from rfl,
            show (8 : Fin 9) = ⟨5 + (3 : Fin 4).val, by omega⟩ from rfl, hG2R]; exact hp4.2
    exact case_9_4_p4 G₂ htf₂
      (fun v => le_of_le_of_eq (hδ₁ (ρ v)) (card_filter_comap G₁ ρ v).symm)
      (fun v => le_of_eq_of_le (card_filter_comap G₁ ρ v) (hΔ₁ (ρ v)))
      (fun u v huv => (hem₁ (ρ u) (ρ v) huv).imp
        (fun h => (card_filter_comap G₁ ρ u).trans h) (fun h => (card_filter_comap G₁ ρ v).trans h))
      h0₂ (fun u hu1 hu4 => card_filter_eq_dec.trans (hNdeg₂ u hu1 hu4)) hR_spec

private lemma simple_tf_supereulerian {n : ℕ} (hn9 : n ≤ 9) (G : SimpleGraph (Fin n))
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hδ : ∀ v, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (hne : 0 < n) :
    SimpleSupereulerian G := by
  apply simpleSupereulerian_of_edgeMinimal _ G htf hδ
  intro G htf hδ hem
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hne⟩, Finset.mem_univ _⟩
  obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun v => (Finset.univ.filter (G.Adj v)).card) huniv_ne
  generalize hd_eq : (Finset.univ.filter (G.Adj v₀)).card = d
  obtain ⟨σ, hσ0, hσN⟩ := exists_canon_equiv G v₀
  rw [hd_eq] at hσN
  apply simpleSupereulerian_of_equiv G σ
  generalize hG1 : G.comap σ = G₁
  have htf₁ : ∀ a b c, G₁.Adj a b → G₁.Adj b c → ¬ G₁.Adj a c := by
    subst hG1; exact fun a b c h1 h2 h3 => htf (σ a) (σ b) (σ c) h1 h2 h3
  have hdeg₁ : ∀ v : Fin n, (Finset.univ.filter (G₁.Adj v)).card =
      (Finset.univ.filter (G.Adj (σ v))).card := by
    subst hG1; exact fun v => card_filter_comap G σ v
  have h0₁ : ∀ u : Fin n, 1 ≤ u.val ∧ u.val ≤ d ↔ G₁.Adj ⟨0, hne⟩ u := by
    subst hG1; intro u
    have hσ0' : σ ⟨0, hne⟩ = v₀ := hσ0
    simpa [SimpleGraph.comap, hσ0'] using hσN u
  have hem₁ : ∀ u v, G₁.Adj u v → (Finset.univ.filter (G₁.Adj u)).card = 3 ∨
      (Finset.univ.filter (G₁.Adj v)).card = 3 := by
    subst hG1; exact fun u v huv => (hem (σ u) (σ v) huv).imp
      (fun h => (card_filter_comap G σ u).trans h) (fun h => (card_filter_comap G σ v).trans h)
  clear hG1
  have hδ₁ : ∀ v, 3 ≤ (Finset.univ.filter (G₁.Adj v)).card := fun v => by rw [hdeg₁]; exact hδ (σ v)
  have hΔ₁ : ∀ v, (Finset.univ.filter (G₁.Adj v)).card ≤ d := fun v => by
    rw [hdeg₁, ← hd_eq]; exact hv₀_max (σ v) (Finset.mem_univ _)
  have hd3 : 3 ≤ d := hd_eq ▸ hδ v₀
  have h0d : (Finset.univ.filter (G₁.Adj ⟨0, hne⟩)).card = d := by rw [hdeg₁, hσ0, hd_eq]
  have hd_lt : d < n := by
    have hnot : ⟨0, hne⟩ ∉ Finset.univ.filter (G₁.Adj ⟨0, hne⟩) := by simp [G₁.irrefl]
    have hsub : Finset.univ.filter (G₁.Adj ⟨0, hne⟩) ⊆ Finset.univ.erase ⟨0, hne⟩ :=
      fun x hx => Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hx), Finset.mem_univ x⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, h0d] at hle
    omega
  have hNdeg : ∀ u : Fin n, 1 ≤ u.val → u.val ≤ d →
      (Finset.univ.filter (G₁.Adj u)).card = 3 := by
    intro u hu1 hud
    by_cases hd3' : d = 3
    · have := hδ₁ u; have := hΔ₁ u; omega
    · have h0u : G₁.Adj ⟨0, hne⟩ u := (h0₁ u).mp ⟨hu1, hud⟩
      rcases hem₁ ⟨0, hne⟩ u h0u with h | h
      · omega
      · exact h
  have hn_ge : d + 3 ≤ n := by
    let u₁ : Fin n := ⟨1, by omega⟩
    obtain ⟨_, b, _, _, _, _, _⟩ :=
      exists_pair_choice G₁ htf₁ h0₁ hNdeg hne hd_lt u₁ (by simp [u₁]) (by simp [u₁]; omega)
    have := b.isLt; omega
  -- Case 1: |R| = 2 (K_{3, d})
  by_cases hR2 : n = d + 3
  · have hsub : ∀ u v : Fin n, adjK3d n u v = true → G₁.Adj u v := by
      intro u v huv
      have hNtoR : ∀ x y : Fin n, 1 ≤ x.val → x.val ≤ d → d + 1 ≤ y.val → G₁.Adj x y := by
        intro x y hx1 hxd hyR
        obtain ⟨a, b, haR, hbR, hab, _, hiff⟩ :=
          exists_pair_choice G₁ htf₁ h0₁ hNdeg hne hd_lt x hx1 hxd
        have hya : y = a ∨ y = b := by
          have := a.isLt; have := b.isLt; have := y.isLt
          have : y.val = a.val ∨ y.val = b.val := by omega
          rcases this with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        exact (hiff y).mpr (Or.inr hya)
      simp only [adjK3d, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at huv
      have hd_eq' : n - 3 = d := by omega
      rw [hd_eq'] at huv
      rcases huv with ⟨(hu | hu) | hu, hv1, hvd⟩ | ⟨(hv | hv) | hv, hu1, hud⟩
      · have : u = ⟨0, hne⟩ := Fin.ext hu; rw [this]; exact (h0₁ v).mp ⟨hv1, hvd⟩
      · exact (hNtoR v u hv1 hvd (by omega)).symm
      · exact (hNtoR v u hv1 hvd (by omega)).symm
      · have : v = ⟨0, hne⟩ := Fin.ext hv; rw [this]; exact ((h0₁ u).mp ⟨hu1, hud⟩).symm
      · exact hNtoR u v hu1 hud (by omega)
      · exact hNtoR u v hu1 hud (by omega)
    have hn_cases : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hn_cases with rfl | rfl | rfl | rfl
    · exact supereulerian_of_sub_adj (by omega) G₁ (adjK3d 6) hsub witK33 check_K33
    · exact supereulerian_of_sub_adj (by omega) G₁ (adjK3d 7) hsub witK34 check_K34
    · exact supereulerian_of_sub_adj (by omega) G₁ (adjK3d 8) hsub witK35 check_K35
    · exact supereulerian_of_sub_adj (by omega) G₁ (adjK3d 9) hsub witK36 check_K36
  -- Remaining cases: (n, d) ∈ {(8, 4), (9, 5), (8, 3), (9, 4)}
  · have hnot93 : ¬ (n = 9 ∧ d = 3) := by
      rintro ⟨rfl, hd3'⟩
      have hev := even_sum_deg_simple G₁
      have h3 : ∀ v : Fin 9, (Finset.univ.filter (G₁.Adj v)).card = 3 := by
        intro v; have := hδ₁ v; have := hΔ₁ v; omega
      have h27 : ∑ _v : Fin 9, (3 : ℕ) = 27 := by decide
      rw [Finset.sum_congr rfl (fun v _ => h3 v), h27] at hev
      rcases hev with ⟨k, hk⟩; omega
    have hnot73 : ¬ (n = 7 ∧ d = 3) := by
      rintro ⟨rfl, hd3'⟩
      have hev := even_sum_deg_simple G₁
      have h3 : ∀ v : Fin 7, (Finset.univ.filter (G₁.Adj v)).card = 3 := by
        intro v; have := hδ₁ v; have := hΔ₁ v; omega
      have h21 : ∑ _v : Fin 7, (3 : ℕ) = 21 := by decide
      rw [Finset.sum_congr rfl (fun v _ => h3 v), h21] at hev
      rcases hev with ⟨k, hk⟩; omega
    have hsumR_eq : ∀ (r : ℕ) (hdr : 1 + d + r = n),
        (∑ i : Fin r, (Finset.univ.filter (G₁.Adj ⟨1 + d + i.val, by omega⟩)).card) =
        (∑ i : Fin r, (Finset.univ.filter (fun j : Fin r =>
          G₁.Adj ⟨1 + d + i.val, by omega⟩ ⟨1 + d + j.val, by omega⟩)).card) + 2 * d := by
      intro r hdr
      have hsplit : ∀ i : Fin r,
          (Finset.univ.filter (G₁.Adj ⟨1 + d + i.val, by omega⟩)).card =
          (Finset.univ.filter (fun j : Fin r =>
            G₁.Adj ⟨1 + d + i.val, by omega⟩ ⟨1 + d + j.val, by omega⟩)).card +
          (Finset.univ.filter (fun k : Fin d =>
            G₁.Adj ⟨1 + k.val, by omega⟩ ⟨1 + d + i.val, by omega⟩)).card := by
        intro i
        let ri : Fin n := ⟨1 + d + i.val, by omega⟩
        have hnot0 : ¬ G₁.Adj ri ⟨0, hne⟩ := by
          intro h; have := (h0₁ ri).mpr h.symm; dsimp [ri] at this; omega
        let S_R := (Finset.univ.filter (G₁.Adj ri)).filter (fun w => d + 1 ≤ w.val)
        let S_N := (Finset.univ.filter (G₁.Adj ri)).filter (fun w => ¬ (d + 1 ≤ w.val))
        have hpart : (Finset.univ.filter (G₁.Adj ri)).card = S_R.card + S_N.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
          congr 1; ext w
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_R, S_N]
          by_cases h : d + 1 ≤ w.val <;> simp [h]
        rw [hpart]
        congr 1
        · refine Finset.card_bij (fun w hw => ⟨w.val - (1 + d), by omega⟩) ?_ ?_ ?_
          · intro w hw
            have h1 := Finset.mem_filter.mp hw
            have h2 := (Finset.mem_filter.mp h1.1).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hw_eq : (⟨1 + d + (w.val - (1 + d)), by omega⟩ : Fin n) = w :=
              Fin.ext (by dsimp; omega)
            rw [hw_eq]; exact h2
          · intro a ha b hb hab
            have ha1 := (Finset.mem_filter.mp ha).2
            have hb1 := (Finset.mem_filter.mp hb).2
            have hval := congrArg Fin.val hab; dsimp at hval
            exact Fin.ext (by omega)
          · intro j hj
            refine ⟨⟨1 + d + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by dsimp; omega⟩, ?_⟩
            ext; dsimp; omega
        · refine Finset.card_bij (fun w hw => ⟨w.val - 1, by
            have h1 := Finset.mem_filter.mp hw; omega⟩) ?_ ?_ ?_
          · intro w hw
            have h1 := Finset.mem_filter.mp hw
            have h2 := (Finset.mem_filter.mp h1.1).2
            have hw0 : w.val ≠ 0 := fun h => hnot0 (by rwa [show w = ⟨0, hne⟩ from Fin.ext h] at h2)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have : (⟨1 + (w.val - 1), by omega⟩ : Fin n) = w := Fin.ext (by dsimp; omega)
            rw [this]; exact h2.symm
          · intro a ha b hb hab
            have ha1 := (Finset.mem_filter.mp ha).1
            have hb1 := (Finset.mem_filter.mp hb).1
            have ha0 : a.val ≠ 0 := fun h => hnot0 (by have h' := (Finset.mem_filter.mp ha1).2; rwa [show a = ⟨0, hne⟩ from Fin.ext h] at h')
            have hb0 : b.val ≠ 0 := fun h => hnot0 (by have h' := (Finset.mem_filter.mp hb1).2; rwa [show b = ⟨0, hne⟩ from Fin.ext h] at h')
            have hval := congrArg Fin.val hab; dsimp at hval
            exact Fin.ext (by omega)
          · intro k hk
            refine ⟨⟨1 + k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hk).2).symm⟩, by dsimp; omega⟩, ?_⟩
            ext; dsimp; omega
      rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib]
      congr 1
      have hcount : ∀ k : Fin d,
          (Finset.univ.filter (fun i : Fin r =>
            G₁.Adj ⟨1 + k.val, by omega⟩ ⟨1 + d + i.val, by omega⟩)).card = 2 := by
        intro k
        obtain ⟨a, b, haR, hbR, hab, _, hiff⟩ :=
          exists_pair_choice G₁ htf₁ h0₁ hNdeg hne hd_lt ⟨1 + k.val, by omega⟩
            (by dsimp; omega) (by dsimp; omega)
        have hset : Finset.univ.filter (fun i : Fin r =>
            G₁.Adj ⟨1 + k.val, by omega⟩ ⟨1 + d + i.val, by omega⟩) =
            {⟨a.val - (1 + d), by omega⟩, ⟨b.val - (1 + d), by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hiff]
          constructor
          · rintro (h0' | ha' | hb')
            · omega
            · left; ext; have := congrArg Fin.val ha'; dsimp at this ⊢; omega
            · right; ext; have := congrArg Fin.val hb'; dsimp at this ⊢; omega
          · rintro (rfl | rfl)
            · right; left; ext; dsimp; omega
            · right; right; ext; dsimp; omega
        rw [hset, Finset.card_pair]
        intro heq; have := congrArg Fin.val heq; simp only at this; omega
      have hswap : (∑ i : Fin r, (Finset.univ.filter (fun k : Fin d =>
            G₁.Adj ⟨1 + k.val, by omega⟩ ⟨1 + d + i.val, by omega⟩)).card) =
          ∑ k : Fin d, (Finset.univ.filter (fun i : Fin r =>
            G₁.Adj ⟨1 + k.val, by omega⟩ ⟨1 + d + i.val, by omega⟩)).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [hswap]; simp [hcount, mul_comm]
    clear hd_eq
    have hcases : (n = 8 ∧ d = 4) ∨ (n = 9 ∧ d = 5) ∨ (n = 8 ∧ d = 3) ∨ (n = 9 ∧ d = 4) := by
      by_cases h1 : n = 9 ∧ d = 3
      · exact (hnot93 h1).elim
      · by_cases h2 : n = 7 ∧ d = 3
        · exact (hnot73 h2).elim
        · omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact case_8_4 G₁ htf₁ hδ₁ hΔ₁ hem₁ h0₁ hNdeg (hsumR_eq 3 rfl)
    · exact case_9_5 G₁ htf₁ hδ₁ hΔ₁ hem₁ h0₁ hNdeg
    · exact case_8_3 G₁ htf₁ hδ₁ hΔ₁ hem₁ h0₁ hNdeg (hsumR_eq 4 rfl)
    · exact case_9_4 G₁ htf₁ hδ₁ hΔ₁ hem₁ h0₁ hNdeg (hsumR_eq 4 rfl)

end Layer4

/-!
## Layer 5: Strong induction assembling Layers 1-4 for all bridgeless multigraphs with |V| <= 9
-/

private lemma twoEulerianCover_of_simple_tf {n m : ℕ} (hn9 : n ≤ 9) (hne : 0 < n)
    (tail head : Fin m → Fin n)
    (hnoloop : ∀ e, tail e ≠ head e)
    (hnopar : ∀ e₁ e₂, e₁ ≠ e₂ → ¬ ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨
      (tail e₁ = head e₂ ∧ head e₁ = tail e₂)))
    (hnotri : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
      (∃ e, (tail e = a ∧ head e = b) ∨ (tail e = b ∧ head e = a)) →
      (∃ e, (tail e = b ∧ head e = c) ∨ (tail e = c ∧ head e = b)) →
      ¬ ∃ e, (tail e = c ∧ head e = a) ∨ (tail e = a ∧ head e = c))
    (hdeg3 : ∀ v : Fin n, 3 ≤ (Finset.univ.filter (fun e => tail e = v ∨ head e = v)).card) :
    TwoEulerianCover tail head := by
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => ∃ e : Fin m, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u)
      symm := ⟨fun _ _ ⟨e, h⟩ => ⟨e, h.symm⟩⟩
      loopless := ⟨fun _ ⟨e, h⟩ => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hnoloop e (h1.trans h2.symm)⟩ }
  have htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
    intro a b c hab hbc hac
    exact hnotri a b c (G.ne_of_adj hab) (G.ne_of_adj hbc) (G.ne_of_adj hac) hab hbc hac.symm
  have hδ : ∀ v : Fin n, 3 ≤ (Finset.univ.filter (G.Adj v)).card := by
    intro v
    have hbij : (Finset.univ.filter (fun e : Fin m => tail e = v ∨ head e = v)).card =
        (Finset.univ.filter (G.Adj v)).card := by
      refine Finset.card_bij (fun e _ => if tail e = v then head e else tail e) ?_ ?_ ?_
      · intro e he
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, ?_⟩
        rcases (Finset.mem_filter.mp he).2 with ht | hh
        · simp [ht]
        · have hne : tail e ≠ v := fun h => hnoloop e (h.trans hh.symm)
          simp [hne, hh]
      · intro e₁ he₁ e₂ he₂ heq
        by_contra hne
        rcases (Finset.mem_filter.mp he₁).2 with ht₁ | hh₁ <;>
          rcases (Finset.mem_filter.mp he₂).2 with ht₂ | hh₂
        · simp only [ht₁, ht₂, ↓reduceIte] at heq
          exact hnopar e₁ e₂ hne (Or.inl ⟨ht₁.trans ht₂.symm, heq⟩)
        · have hne2 : tail e₂ ≠ v := fun h => hnoloop e₂ (h.trans hh₂.symm)
          simp only [ht₁, hne2, ↓reduceIte] at heq
          exact hnopar e₁ e₂ hne (Or.inr ⟨ht₁.trans hh₂.symm, heq⟩)
        · have hne1 : tail e₁ ≠ v := fun h => hnoloop e₁ (h.trans hh₁.symm)
          simp only [hne1, ht₂, ↓reduceIte] at heq
          exact hnopar e₁ e₂ hne (Or.inr ⟨heq, hh₁.trans ht₂.symm⟩)
        · have hne1 : tail e₁ ≠ v := fun h => hnoloop e₁ (h.trans hh₁.symm)
          have hne2 : tail e₂ ≠ v := fun h => hnoloop e₂ (h.trans hh₂.symm)
          simp only [hne1, hne2, ↓reduceIte] at heq
          exact hnopar e₁ e₂ hne (Or.inl ⟨heq, hh₁.trans hh₂.symm⟩)
      · intro w hw
        obtain ⟨e, he⟩ := (Finset.mem_filter.mp hw).2
        rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ht⟩, by rw [if_pos ht, hh]⟩
        · have hne : tail e ≠ v := fun h => hnoloop e (h.trans hh.symm)
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hh⟩, by rw [if_neg hne, ht]⟩
    rw [← hbij]
    exact hdeg3 v
  obtain ⟨H, hHG, hHev, hHconn⟩ := simple_tf_supereulerian hn9 G htf
    (fun v => le_of_le_of_eq (hδ v) card_filter_eq_dec) hne
  apply twoEulerianCover_of_supereulerian
  let CH : Finset (Fin m) := Finset.univ.filter (fun e => H.Adj (tail e) (head e))
  refine ⟨CH, ?_, ?_⟩
  · intro v
    have hbij : (CH.filter (fun e => tail e = v ∨ head e = v)).card =
        (Finset.univ.filter (H.Adj v)).card := by
      refine Finset.card_bij (fun e _ => if tail e = v then head e else tail e) ?_ ?_ ?_
      · intro e he
        have heCH := (Finset.mem_filter.mp he).1
        have heH : H.Adj (tail e) (head e) := (Finset.mem_filter.mp heCH).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (Finset.mem_filter.mp he).2 with ht | hh
        · rw [if_pos ht]; rwa [← ht]
        · have hne : tail e ≠ v := fun h => hnoloop e (h.trans hh.symm)
          rw [if_neg hne, ← hh]; exact heH.symm
      · intro e₁ he₁ e₂ he₂ heq
        by_contra hne
        rcases (Finset.mem_filter.mp he₁).2 with ht₁ | hh₁ <;>
          rcases (Finset.mem_filter.mp he₂).2 with ht₂ | hh₂
        · simp only [ht₁, ht₂, ↓reduceIte] at heq
          exact hnopar e₁ e₂ hne (Or.inl ⟨ht₁.trans ht₂.symm, heq⟩)
        · have hne2 : tail e₂ ≠ v := fun h => hnoloop e₂ (h.trans hh₂.symm)
          simp only [ht₁, hne2, ↓reduceIte] at heq
          exact hnopar e₁ e₂ hne (Or.inr ⟨ht₁.trans hh₂.symm, heq⟩)
        · have hne1 : tail e₁ ≠ v := fun h => hnoloop e₁ (h.trans hh₁.symm)
          simp only [hne1, ht₂, ↓reduceIte] at heq
          exact hnopar e₁ e₂ hne (Or.inr ⟨heq, hh₁.trans ht₂.symm⟩)
        · have hne1 : tail e₁ ≠ v := fun h => hnoloop e₁ (h.trans hh₁.symm)
          have hne2 : tail e₂ ≠ v := fun h => hnoloop e₂ (h.trans hh₂.symm)
          simp only [hne1, hne2, ↓reduceIte] at heq
          exact hnopar e₁ e₂ hne (Or.inl ⟨heq, hh₁.trans hh₂.symm⟩)
      · intro w hw
        have hvw : H.Adj v w := (Finset.mem_filter.mp hw).2
        obtain ⟨e, he⟩ := hHG hvw
        rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [ht, hh]⟩,
            Or.inl ht⟩, by rw [if_pos ht, hh]⟩
        · have hne : tail e ≠ v := fun h => hnoloop e (h.trans hh.symm)
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ht, hh]; exact hvw.symm⟩,
            Or.inr hh⟩, by rw [if_neg hne, ht]⟩
    have hdeg_eq : degPar tail head CH v = ((CH.filter (fun e => tail e = v ∨ head e = v)).card : ZMod 2) := by
      unfold degPar
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      rw [← Finset.sum_subset (Finset.filter_subset (fun e => tail e = v ∨ head e = v) CH)]
      · apply Finset.sum_congr rfl
        intro e he
        unfold inc
        rcases (Finset.mem_filter.mp he).2 with ht | hh
        · have hhne : head e ≠ v := fun h => hnoloop e (ht.trans h.symm)
          simp [ht, hhne]
        · have htne : tail e ≠ v := fun h => hnoloop e (h.trans hh.symm)
          simp [hh, htne]
      · intro e he hnot
        have hnot' : ¬ (tail e = v ∨ head e = v) := fun h => hnot (Finset.mem_filter.mpr ⟨he, h⟩)
        push Not at hnot'
        simp [inc, hnot'.1, hnot'.2]
    rw [hdeg_eq, hbij]
    obtain ⟨k, hk⟩ := hHev v
    rw [hk]
    push_cast
    exact zmod2_add_self _
  · intro u v
    obtain ⟨w⟩ := hHconn.preconnected u v
    induction w with
    | nil => exact ⟨[], IsWalk.nil⟩
    | @cons a b c hab _ ih =>
      obtain ⟨L, hL⟩ := ih
      obtain ⟨e, he⟩ := hHG hab
      rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have heCH : e ∈ CH := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [ht, hh]⟩
        exact ⟨(e, true) :: L, IsWalk.cons heCH (by simp [stepEnd, ht, hh]) hL⟩
      · have heCH : e ∈ CH := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ht, hh]; exact hab.symm⟩
        exact ⟨(e, false) :: L, IsWalk.cons heCH (by simp [stepEnd, ht, hh]) hL⟩

private lemma twoEulerianCover_le9 :
    ∀ (N : ℕ) (n m : ℕ), n + m = N → n ≤ 9 →
      ∀ (tail head : Fin m → Fin n), Bridgeless tail head →
        TwoEulerianCover tail head := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro n m hNm hn9 tail head hbr
    have hIH : ∀ {V' E' : Type} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
        (t' h' : E' → V'),
        Fintype.card V' + Fintype.card E' < N → Fintype.card V' ≤ 9 →
        Bridgeless t' h' → TwoEulerianCover t' h' := by
      intro V' E' _ _ _ _ t' h' hlt hle9 hbr'
      let eV := Fintype.equivFin V'
      let eE := Fintype.equivFin E'
      let t2 : Fin (Fintype.card E') → Fin (Fintype.card V') := fun e => eV (t' (eE.symm e))
      let h2 : Fin (Fintype.card E') → Fin (Fintype.card V') := fun e => eV (h' (eE.symm e))
      have ht2 : ∀ e, t2 (eE e) = eV (t' e) := fun e => by simp [t2]
      have hh2 : ∀ e, h2 (eE e) = eV (h' e) := fun e => by simp [h2]
      have hbr2 : Bridgeless t2 h2 := bridgeless_of_equiv eV eE t' h' t2 h2 ht2 hh2 hbr'
      have hcov2 := ih _ hlt (Fintype.card V') (Fintype.card E') rfl hle9 t2 h2 hbr2
      exact twoEulerianCover_of_equiv eV eE t' h' t2 h2 ht2 hh2 hcov2
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨∅, ∅, fun _ => by simp [degPar], fun _ => by simp [degPar], by ext e; exact Fin.elim0 e⟩
    have hne : 0 < n := by
      let e₀ : Fin m := ⟨0, by omega⟩
      exact Fin.pos (tail e₀)
    -- Step 1: Loop
    by_cases hloop : ∃ e : Fin m, tail e = head e
    · obtain ⟨e₀, he₀⟩ := hloop
      apply reduce_loop tail head he₀
      have hcardE : Fintype.card {e : Fin m // e ≠ e₀} = m - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have hbr' : Bridgeless (fun e : {e : Fin m // e ≠ e₀} => tail e.1)
          (fun e : {e : Fin m // e ≠ e₀} => head e.1) := by
        have hsub := bridgeless_contract tail head hbr (Fin n) id {e₀}
          (fun e he => by rw [Finset.mem_singleton.mp he]; exact he₀)
        let eE : {e : Fin m // e ∉ ({e₀} : Finset (Fin m))} ≃ {e : Fin m // e ≠ e₀} :=
          Equiv.subtypeEquivRight (fun e => by simp)
        exact bridgeless_of_equiv (Equiv.refl _) eE _ _ _ _ (fun _ => rfl) (fun _ => rfl) hsub
      exact hIH _ _ (by rw [Fintype.card_fin, hcardE]; omega) (by rw [Fintype.card_fin]; exact hn9) hbr'
    push Not at hloop
    -- Step 2: Parallel edges
    by_cases hpar : ∃ e₁ e₂ : Fin m, e₁ ≠ e₂ ∧
        ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂))
    · obtain ⟨e₁, e₂, he12, hdir⟩ := hpar
      let u := tail e₁; let v := head e₁
      have huv : u ≠ v := hloop e₁
      have h1 : (tail e₁ = u ∧ head e₁ = v) ∨ (tail e₁ = v ∧ head e₁ = u) := Or.inl ⟨rfl, rfl⟩
      have h2 : (tail e₂ = u ∧ head e₂ = v) ∨ (tail e₂ = v ∧ head e₂ = u) := by
        rcases hdir with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨a.symm, b.symm⟩
        · exact Or.inr ⟨b.symm, a.symm⟩
      apply reduce_parallel tail head huv he12 h1 h2
      let D : Finset (Fin m) := {e₁, e₂}
      let φ : Fin n → {x : Fin n // x ≠ v} := fun x => if h : x = v then ⟨u, huv⟩ else ⟨x, h⟩
      have hD : ∀ e ∈ D, φ (tail e) = φ (head e) := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | hm2
        · simp [φ, u, v, huv]
        · rw [Finset.mem_singleton.mp hm2]
          rcases h2 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [φ, ht, hh, huv]
      have hbr' := bridgeless_contract tail head hbr {x : Fin n // x ≠ v} φ D hD
      have hcardV : Fintype.card {x : Fin n // x ≠ v} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have hcardE : Fintype.card {e : Fin m // e ∉ D} = m - 2 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_pair he12]
      exact hIH _ _ (by rw [hcardV, hcardE]; omega) (by rw [hcardV]; omega) hbr'
    push Not at hpar
    -- Step 3: Degree-0 vertex
    by_cases hdeg0 : ∃ v : Fin n, ∀ e : Fin m, tail e ≠ v ∧ head e ≠ v
    · obtain ⟨v, hv⟩ := hdeg0
      apply reduce_deg0 tail head hv
      have hcardV : Fintype.card {x : Fin n // x ≠ v} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have hbr' : Bridgeless (fun e : Fin m => (⟨tail e, (hv e).1⟩ : {x : Fin n // x ≠ v}))
          (fun e : Fin m => (⟨head e, (hv e).2⟩ : {x : Fin n // x ≠ v})) := by
        intro e
        have hreach := hbr e
        have hlift : ∀ x y : Fin n, Relation.ReflTransGen (AdjWithout tail head e) x y →
            ∀ (hx : x ≠ v) (hy : y ≠ v),
            Relation.ReflTransGen (AdjWithout (fun e : Fin m => (⟨tail e, (hv e).1⟩ : {x : Fin n // x ≠ v}))
              (fun e : Fin m => (⟨head e, (hv e).2⟩ : {x : Fin n // x ≠ v})) e) ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y hr
          induction hr with
          | refl => intro hx hy; exact Relation.ReflTransGen.refl
          | @tail b c _ hstep ih =>
            intro hx hc
            obtain ⟨e', he'_ne, hdir⟩ := hstep
            have hb : b ≠ v := by
              rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact (hv e').1
              · exact (hv e').2
            apply Relation.ReflTransGen.tail (ih hx hb)
            refine ⟨e', he'_ne, ?_⟩
            rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
            · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
        exact hlift _ _ hreach (hv e).1 (hv e).2
      exact hIH _ _ (by rw [hcardV, Fintype.card_fin]; omega) (by rw [hcardV]; omega) hbr'
    -- Step 4: Every vertex has degree >= 2 (deg-1 impossible by Bridgeless)
    have hdeg_ge2 : ∀ v : Fin n, 2 ≤ (Finset.univ.filter (fun e => tail e = v ∨ head e = v)).card := by
      intro v
      by_contra hlt
      have hpos : 0 < (Finset.univ.filter (fun e => tail e = v ∨ head e = v)).card := by
        by_contra h0
        have hemp : Finset.univ.filter (fun e => tail e = v ∨ head e = v) = ∅ :=
          Finset.card_eq_zero.mp (by omega)
        apply hdeg0
        refine ⟨v, fun e => ?_⟩
        by_contra hinc
        have : e ∈ Finset.univ.filter (fun e => tail e = v ∨ head e = v) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hnot; push Not at hnot; exact hinc hnot
        rw [hemp] at this
        exact Finset.notMem_empty e this
      have h1 : (Finset.univ.filter (fun e => tail e = v ∨ head e = v)).card = 1 := by omega
      obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp h1
      have he₀_mem : tail e₀ = v ∨ head e₀ = v := by
        have hm : e₀ ∈ Finset.univ.filter (fun e => tail e = v ∨ head e = v) := by
          rw [he₀_eq]; exact Finset.mem_singleton_self e₀
        exact (Finset.mem_filter.mp hm).2
      have hno_step : ∀ x y, AdjWithout tail head e₀ x y → x ≠ v ∧ y ≠ v := by
        intro x y ⟨e', he'_ne, hdir⟩
        have hnotv : ¬ (tail e' = v ∨ head e' = v) := by
          intro hinc
          have hm : e' ∈ Finset.univ.filter (fun e => tail e = v ∨ head e = v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
          rw [he₀_eq, Finset.mem_singleton] at hm
          exact he'_ne hm
        push Not at hnotv
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnotv
        · exact ⟨hnotv.2, hnotv.1⟩
      have hreach_v : ∀ x y, Relation.ReflTransGen (AdjWithout tail head e₀) x y → (x = v → y = v) ∧ (y = v → x = v) := by
        intro x y hr
        induction hr with
        | refl => exact ⟨id, id⟩
        | @tail b c _ hstep ih =>
          have ⟨hb, hc⟩ := hno_step b c hstep
          exact ⟨fun hx => (hb (ih.1 hx)).elim, fun hy => (hc hy).elim⟩
      have hth := hreach_v _ _ (hbr e₀)
      rcases he₀_mem with ht | hh
      · exact hloop e₀ (ht.trans (hth.1 ht).symm)
      · exact hloop e₀ ((hth.2 hh).trans hh.symm)
    -- Step 5: Degree-2 vertex suppression
    by_cases hdeg2 : ∃ v : Fin n, (Finset.univ.filter (fun e => tail e = v ∨ head e = v)).card = 2
    · obtain ⟨v, hv2⟩ := hdeg2
      obtain ⟨e₁, e₂, he12, hset⟩ := Finset.card_eq_two.mp hv2
      have he1_inc : tail e₁ = v ∨ head e₁ = v := by
        have hm : e₁ ∈ Finset.univ.filter (fun e => tail e = v ∨ head e = v) := by
          rw [hset]; exact Finset.mem_insert_self _ _
        exact (Finset.mem_filter.mp hm).2
      have he2_inc : tail e₂ = v ∨ head e₂ = v := by
        have hm : e₂ ∈ Finset.univ.filter (fun e => tail e = v ∨ head e = v) := by
          rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact (Finset.mem_filter.mp hm).2
      let u := if tail e₁ = v then head e₁ else tail e₁
      let w := if tail e₂ = v then head e₂ else tail e₂
      have hvu : u ≠ v := by
        dsimp [u]
        rcases he1_inc with ht | hh
        · rw [if_pos ht]; exact fun h => hloop e₁ (ht.trans h.symm)
        · have hne' : tail e₁ ≠ v := fun h => hloop e₁ (h.trans hh.symm)
          rw [if_neg hne']; exact hne'
      have hvw : w ≠ v := by
        dsimp [w]
        rcases he2_inc with ht | hh
        · rw [if_pos ht]; exact fun h => hloop e₂ (ht.trans h.symm)
        · have hne' : tail e₂ ≠ v := fun h => hloop e₂ (h.trans hh.symm)
          rw [if_neg hne']; exact hne'
      have h1 : (tail e₁ = u ∧ head e₁ = v) ∨ (tail e₁ = v ∧ head e₁ = u) := by
        dsimp [u]
        rcases he1_inc with ht | hh
        · exact Or.inr ⟨ht, by simp [ht]⟩
        · have hne' : tail e₁ ≠ v := fun h => hloop e₁ (h.trans hh.symm)
          exact Or.inl ⟨by simp [hne'], hh⟩
      have h2 : (tail e₂ = w ∧ head e₂ = v) ∨ (tail e₂ = v ∧ head e₂ = w) := by
        dsimp [w]
        rcases he2_inc with ht | hh
        · exact Or.inr ⟨ht, by simp [ht]⟩
        · have hne' : tail e₂ ≠ v := fun h => hloop e₂ (h.trans hh.symm)
          exact Or.inl ⟨by simp [hne'], hh⟩
      have honly : ∀ e : Fin m, tail e = v ∨ head e = v → e = e₁ ∨ e = e₂ := by
        intro e he
        have hm : e ∈ Finset.univ.filter (fun e => tail e = v ∨ head e = v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
        rw [hset, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm
      apply reduce_deg2 tail head hvu hvw he12 h1 h2 honly
      have hbr' := bridgeless_suppress_deg2 tail head hbr hvu hvw he12 h1 h2 honly
      have hcardV : Fintype.card {x : Fin n // x ≠ v} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have hcardE : Fintype.card (Option {e : Fin m // e ∉ ({e₁, e₂} : Finset (Fin m))}) = m - 1 := by
        rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
          Finset.card_pair he12]
        have hm2 : 2 ≤ m := by
          have : ({e₁, e₂} : Finset (Fin m)).card ≤ (Finset.univ : Finset (Fin m)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          rw [Finset.card_pair he12, Finset.card_univ, Fintype.card_fin] at this
          exact this
        omega
      exact hIH _ _ (by rw [hcardV, hcardE]; omega) (by rw [hcardV]; omega) hbr'
    -- Step 6: Triangle contraction
    by_cases htri : ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        (∃ e₁, (tail e₁ = a ∧ head e₁ = b) ∨ (tail e₁ = b ∧ head e₁ = a)) ∧
        (∃ e₂, (tail e₂ = b ∧ head e₂ = c) ∨ (tail e₂ = c ∧ head e₂ = b)) ∧
        (∃ e₃, (tail e₃ = c ∧ head e₃ = a) ∨ (tail e₃ = a ∧ head e₃ = c))
    · obtain ⟨a, b, c, hab, hbc, hac, ⟨e₁, h1⟩, ⟨e₂, h2⟩, ⟨e₃, h3⟩⟩ := htri
      have he12 : e₁ ≠ e₂ := by
        intro h; subst h; rcases h1 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rcases h2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ <;>
          simp_all
      have he23 : e₂ ≠ e₃ := by
        intro h; subst h; rcases h2 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rcases h3 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ <;>
          simp_all
      have he13 : e₁ ≠ e₃ := by
        intro h; subst h; rcases h1 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rcases h3 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ <;>
          simp_all
      apply reduce_triangle tail head hab hbc hac he12 he23 he13 h1 h2 h3
      let D : Finset (Fin m) := {e₁, e₂, e₃}
      let V' := {x : Fin n // x ≠ b ∧ x ≠ c}
      let φ : Fin n → V' := fun x => if h : x ≠ b ∧ x ≠ c then ⟨x, h⟩ else ⟨a, ⟨hab, hac⟩⟩
      have hD : ∀ e ∈ D, φ (tail e) = φ (head e) := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | hm
        · rcases h1 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [φ, ht, hh, hab, hac]
        · rcases Finset.mem_insert.mp hm with rfl | hm2
          · rcases h2 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [φ, ht, hh, hab, hac, hbc]
          · rw [Finset.mem_singleton.mp hm2]
            rcases h3 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [φ, ht, hh, hab, hac]
      have hbr' := bridgeless_contract tail head hbr V' φ D hD
      have hcardV : Fintype.card V' = n - 2 := by
        have hbc_card : ({b, c} : Finset (Fin n)).card = 2 := Finset.card_pair hbc
        have heq : Fintype.card V' = Fintype.card {x : Fin n // x ∉ ({b, c} : Finset (Fin n))} :=
          Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by simp))
        rw [heq, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hbc_card]
      have hcardD : D.card = 3 := by
        dsimp [D]
        rw [Finset.card_insert_of_notMem (by simp [he12, he13]), Finset.card_pair he23]
      have hcardE : Fintype.card {e : Fin m // e ∉ D} = m - 3 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcardD]
      have hn3 : 3 ≤ n := by
        have : ({a, b, c} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc,
          Finset.card_univ, Fintype.card_fin] at this
        exact this
      exact hIH _ _ (by rw [hcardV, hcardE]; omega) (by rw [hcardV]; omega) hbr'
    -- Step 7: Simple, triangle-free, delta >= 3, n <= 9
    have hdeg3 : ∀ v : Fin n, 3 ≤ (Finset.univ.filter (fun e => tail e = v ∨ head e = v)).card := by
      intro v
      have hge := hdeg_ge2 v
      have hne2 : (Finset.univ.filter (fun e => tail e = v ∨ head e = v)).card ≠ 2 :=
        fun h => hdeg2 ⟨v, h⟩
      omega
    have hnotri : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
        (∃ e, (tail e = a ∧ head e = b) ∨ (tail e = b ∧ head e = a)) →
        (∃ e, (tail e = b ∧ head e = c) ∨ (tail e = c ∧ head e = b)) →
        ¬ ∃ e, (tail e = c ∧ head e = a) ∨ (tail e = a ∧ head e = c) := by
      intro a b c hab hbc hac h1 h2 h3
      exact htri ⟨a, b, c, hab, hbc, hac, h1, h2, h3⟩
    exact twoEulerianCover_of_simple_tf hn9 hne tail head hloop
      (fun e₁ e₂ hne' h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hpar e₁ e₂ hne').1 h1 h2
        · exact (hpar e₁ e₂ hne').2 h1 h2)
      hnotri hdeg3

theorem OMA.solution : OMA.R_opg_4_flow_conjecture_R1.H1 := by
  intro V E _ _ _ tail head _ hV9 hbr
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin E
  let t2 : Fin (Fintype.card E) → Fin (Fintype.card V) := fun e => eV (tail (eE.symm e))
  let h2 : Fin (Fintype.card E) → Fin (Fintype.card V) := fun e => eV (head (eE.symm e))
  have ht2 : ∀ e, t2 (eE e) = eV (tail e) := fun e => by simp [t2]
  have hh2 : ∀ e, h2 (eE e) = eV (head e) := fun e => by simp [h2]
  have hbr2 : Bridgeless t2 h2 := bridgeless_of_equiv eV eE tail head t2 h2 ht2 hh2 hbr
  have hcov2 : TwoEulerianCover t2 h2 :=
    twoEulerianCover_le9 (Fintype.card V + Fintype.card E) (Fintype.card V) (Fintype.card E)
      rfl hV9 t2 h2 hbr2
  have hcov : TwoEulerianCover tail head :=
    twoEulerianCover_of_equiv eV eE tail head t2 h2 ht2 hh2 hcov2
  exact flow4_of_twoEulerianCover tail head hcov

end ClassicalProof
