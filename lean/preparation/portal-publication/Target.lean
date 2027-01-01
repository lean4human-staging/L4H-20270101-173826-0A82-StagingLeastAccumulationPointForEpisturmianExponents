import Mathlib

-- Adapted from Lean4Human 1A60 (Apache-2.0), revision 727bf7afb97244ca9de60b0e397fda1edb892494.
-- The answer is specified by finite cycles, independent of the infinite words.
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d →
  let isPrefix (initial whole : List (Fin d)) : Prop :=
    ∃ tail : List (Fin d), whole = initial ++ tail
  let occurs (word : ℕ → Fin d) (block : List (Fin d)) : Prop :=
    ∃ start : ℕ, ∀ i : Fin block.length, word (start + i.val) = block.get i
  let isStandard (directive standard : ℕ → Fin d) : Prop :=
    ∃ central : ℕ → List (Fin d),
      central 0 = [] ∧
      (∀ k : ℕ,
        let initial := central k ++ [directive k]
        isPrefix initial (central (k + 1)) ∧
          (central (k + 1)).reverse = central (k + 1) ∧
          (∀ other : List (Fin d), isPrefix initial other → other.reverse = other →
            (central (k + 1)).length ≤ other.length)) ∧
      (∀ (k : ℕ) (i : Fin (central k).length), standard i.val = (central k).get i)
  let isRegular (directive : ℕ → Fin d) (a : ℕ → ℕ) : Prop :=
    ∃ (letter : ℕ → Fin d) (start : ℕ → ℕ),
      (∀ k : ℕ, letter (k + d) = letter k) ∧
      (∀ i j : ℕ, i < d → j < d → letter i = letter j → i = j) ∧
      start 0 = 0 ∧
      (∀ k : ℕ, 0 < a k ∧ start (k + 1) = start k + a k) ∧
      (∀ k i : ℕ, i < a k → directive (start k + i) = letter k)
  let dio (word : ℕ → Fin d) : ENNReal :=
    sSup {ρ : ENNReal | ∀ N : ℕ, ∃ initialLength period powerLength : ℕ,
      0 < period ∧ period ≤ powerLength ∧ N ≤ initialLength + powerLength ∧
      (∀ i : ℕ, i + period < powerLength →
        word (initialLength + i) = word (initialLength + i + period)) ∧
      ρ ≤ ((initialLength + powerLength : ℕ) : ENNReal) /
        ((initialLength + period : ℕ) : ENNReal)}
  let spectrum : Set ENNReal :=
    {value | ∃ (a : ℕ → ℕ) (directive standard word : ℕ → Fin d),
      isRegular directive a ∧ isStandard directive standard ∧
      (∀ block : List (Fin d), occurs word block ↔ occurs standard block) ∧
      (d = 2 ∨ ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 3 ≤ a k) ∧
      value = dio word}
  let accumulationPoints : Set ENNReal :=
    {point | ∀ neighborhood : Set ENNReal, neighborhood ∈ nhds point →
      ∃ other : ENNReal, other ∈ spectrum ∧ other ∈ neighborhood ∧ other ≠ point}
  let cycles : Set ENNReal :=
    {v | ∃ (p : ℕ) (a c : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (u z score : ℕ → ℝ),
      0 < p ∧
      (∀ i : ℕ, a (i+p) = a i ∧ c (i+p) = c i ∧
        w (i+p) = w i ∧ u (i+p) = u i ∧ z (i+p) = z i ∧
        1 ≤ a i ∧ a i ≤ 64 ∧ c i ≤ a i) ∧
      (∃ i : ℕ, i < p ∧ 3 ≤ a i) ∧
      (∀ i : ℕ, (∀ j : ℕ, 1 ≤ j → j < d → c (i+j) = a (i+j)) → c i = 0) ∧
      (∀ i : ℕ, i < p →
        let A : ℝ := a i
        let C : ℝ := c i
        let M := A + w i 1
        w i 0 = 1 ∧ (∀ j : ℕ, j < d → 0 < w i j) ∧
        (∀ j : ℕ, j+1 < d → w (i+1) j = (A + w i (j+1)) / M) ∧
        w (i+1) (d-1) = 1 / M ∧
        u (i+1) = (u i + A) / M ∧ z (i+1) = (z i + C) / M ∧
        (∃ h : ℕ, h ≤ d-2 ∧
          (∀ j : ℕ, j < h → c (i+1+j) = a (i+1+j)) ∧
          (h < d-2 → c (i+1+h) < a (i+1+h)) ∧
          let T := w i (1+h)
          let U := u i
          let Z := z i
          let R := U + A - 1
          let B := c (i+p-1)
          score i =
            if c i = 0 then
              if h = d-2 ∧ c (i+d-1) = a (i+d-1) then R
              else if B = 0 ∨ 1 < a i then max (R/(A+T-Z)) (R-Z)
              else R/(A+T-Z)
            else if c i = a i then
              if B = 0 then max (R/(1+T-Z)) ((U-Z)/T) else R/(1+T-Z)
            else if c i + 1 = a i ∧ 0 < B then
              max (U/(1+T-Z)) (max ((U+1-Z)/(1+T)) (R/(2+T-Z)))
            else
              max (max (R-C-Z) ((R-C)/(A+T-C-Z)))
                (max ((R+1-C-Z)/(A+T-C)) (R/(1+A+T-C-Z))))) ∧
      (∃ i : ℕ, i < p ∧ v = ENNReal.ofReal (1 + score i) ∧
        ∀ j : ℕ, j < p → score j ≤ score i)}
  let orderBound (j : ℕ) : ENNReal :=
    sInf {x : ENNReal | ∃ f : Fin (j+1) → ENNReal,
      Function.Injective f ∧ ∀ i, f i ∈ cycles ∧ f i ≤ x}
  let answer : ENNReal :=
    if d = 2 then ENNReal.ofReal ((26 - Real.sqrt 10) / 9)
    else sSup (Set.range orderBound)
  answer ≠ ⊤ ∧ IsLeast accumulationPoints answer
