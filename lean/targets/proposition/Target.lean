import Mathlib

def terracePositions {G : Type*} (advance : G → G → G) (identity : G)
    (steps : List G) : List G :=
  steps.scanl advance identity

def terracePlay {G : Type*} (advance : G → G → G) (identity : G)
    (steps : List G) : Prop :=
  steps.Nodup ∧ identity ∉ steps ∧ (terracePositions advance identity steps).Nodup

def f21Advance (a b : Fin 21) : Fin 21 :=
  ⟨((a.val / 7 + b.val / 7) % 3) * 7 + (a.val % 7 + 2 ^ (a.val / 7) * (b.val % 7)) % 7,
    by omega⟩

def f21Terrace : List (Fin 21) :=
  [1,2,3,5,7,4,8,6,12,17,15,9,14,13,20,11,18,10,19,16]

def f21Terminal (steps : List (Fin 21)) : Prop :=
  let current := steps.foldl f21Advance 0
  ∀ step : Fin 21, step ∈ steps ∨ f21Advance current step ∈ terracePositions f21Advance 0 steps

def wishpool_target_prop : Prop :=
  ∀ ℓ ∈ ([11,13,15,17,19] : List ℕ), ∃ steps : List (Fin 21),
    terracePlay f21Advance 0 steps ∧ f21Terminal steps ∧ steps.length = ℓ
