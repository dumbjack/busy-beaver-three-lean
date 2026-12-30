/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Hong Haomiao (dumbjack).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
Upstream: https://github.com/google-deepmind/formal-conjectures/blob/70bcefc5d66da04b5579a9aa53a90ee1829532c8/FormalConjectures/Wikipedia/BusyBeaver.lean
Definitions vendored verbatim from `google-deepmind/formal-conjectures`:
- `FormalConjecturesForMathlib/Computability/TuringMachine/PostTuringMachine.lean`
- `FormalConjecturesForMathlib/Computability/TuringMachine/BusyBeavers.lean`
- `FormalConjectures/Wikipedia/BusyBeaver.lean`
-/

@[expose] public section

theorem Part.get_eq_get {σ : Type*} {a b : Part σ} (ha : a.Dom) (hb : a.get ha ∈ b) : a = b := by
  have hb' : b.Dom := Part.dom_iff_mem.mpr ⟨a.get ha, hb⟩
  rwa [← Part.eq_get_iff_mem hb', Part.eq_iff_of_dom ha hb'] at hb

namespace StateTransition

lemma dom_of_apply_eq_none {σ : Type*} {f : σ → Option σ} {s : σ} (hf : f s = none) :
    s ∈ eval f s := by
  apply PFun.fix_stop
  simp [hf]

theorem apply_get_eval {σ : Type*} {f : σ → Option σ} {s : σ} (H : (eval f s).Dom) :
    f ((eval f s).get H) = none := by
  have := Part.get_mem H
  rw [mem_eval] at this
  exact this.right

theorem eval_get_eval {σ : Type*} {f : σ → Option σ} {s : σ} (H : (eval f s).Dom) :
    eval f ((eval f s).get H) = eval f s := by
  symm
  apply Part.get_eq_get H (dom_of_apply_eq_none ?_)
  simp [apply_get_eval]

theorem eval_eq_eval {σ : Type*} {f : σ → Option σ} {a a' : σ} (H : f a = some a'):
    eval f a = eval f a' := by
  apply reaches_eval
  apply Relation.ReflTransGen.single
  rw [H]
  rfl

theorem eval_dom_iff {σ : Type*} {f : σ → Option σ} {s : σ} :
    (∃ n, ((Option.bind · f)^[n+1] s) = none) ↔ (eval f s).Dom := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun H ↦ ?_⟩
  · induction n generalizing s with
    | zero =>
      rw [zero_add, Function.iterate_one, Option.bind_some] at hn
      simpa [Part.dom_iff_mem] using ⟨s, dom_of_apply_eq_none hn⟩
    | succ n ih =>
      obtain ha | ⟨a', ha'⟩ := (f s).eq_none_or_eq_some
      · simpa [Part.dom_iff_mem] using ⟨s, dom_of_apply_eq_none ha⟩
      · simp_rw [Function.iterate_succ, Function.comp_apply, Option.bind_some] at hn ih
        simp_rw [ha', Option.bind_some] at hn
        have ih := @ih a' ⟨n, hn⟩ hn
        rwa [eval_eq_eval ha']
  · let C (s) : Prop := (eval f s).Dom → ∃ n, (Option.bind · f)^[n+1] s = none
    apply evalInduction (C := C) (a := s) (h := Part.get_mem H) _ H
    intro a ha h HH
    obtain ha | ⟨a', ha'⟩ := (f a).eq_none_or_eq_some
    · use 0
      simp [ha]
    · obtain ⟨n, hn⟩ := h a' ha' (by rwa [← eval_eq_eval ha'])
      use n + 1
      simp only [Function.iterate_succ, Function.comp_apply, Option.bind_some] at hn
      simp [ha', hn]

end StateTransition

namespace Turing

open Mathlib
open Relation StateTransition
open Nat

namespace BusyBeaver

variable (Γ : Type*)
variable (Λ : Type*)

/-- A Turing machine "statement" is just a command to write a symbol on the tape
(at the current position) and then move left or right. -/
structure Stmt where write ::
  symbol : Γ
  dir : Dir
deriving Inhabited

/-- A Post-Turing machine with symbol type `Γ` and label type `Λ`. -/
@[nolint unusedArguments]
def Machine [Inhabited Λ] :=
  Λ → Γ → Option (Option Λ × Stmt Γ)

instance Machine.inhabited [Inhabited Λ] : Inhabited (Machine Γ Λ) := by
  unfold Machine; infer_instance

/-- The configuration state of a Turing machine during operation. -/
@[ext]
structure Cfg [Inhabited Γ] where
  /-- The current machine state. -/
  q : Option Λ
  /-- The current state of the tape: current symbol, left and right parts. -/
  tape : Tape Γ

variable {Γ Λ}
variable [Inhabited Λ]
variable [Inhabited Γ]

instance Cfg.inhabited : Inhabited (Cfg Γ Λ) := ⟨⟨default, default⟩⟩

namespace Machine

/-- Execution semantics of the Turing machine. -/
def step (M : Machine Γ Λ) : Cfg Γ Λ → Option (Cfg Γ Λ)
| ⟨none, _⟩ => none
| ⟨some q, T⟩ => (M q T.1).map
    fun ⟨q', a⟩ ↦ ⟨q', match a with
    | Stmt.write a d => (T.write a).move d⟩

/-- The statement `Reaches M s₁ s₂`. -/
def Reaches (M : Machine Γ Λ) : Cfg Γ Λ → Cfg Γ Λ → Prop := ReflTransGen fun a b ↦ b ∈ step M a

/-- The initial configuration. -/
def init (l : List Γ) : Cfg Γ Λ := ⟨some default, Tape.mk₁ l⟩

/-- Evaluate a Turing machine on initial input to a final state, if it terminates. -/
def eval (M : Machine Γ Λ) (l : List Γ) : Part (ListBlank Γ) :=
  (StateTransition.eval (step M) (init l)).map fun c ↦ c.tape.right₀

def multiStep (M : Machine Γ Λ) (config : Cfg Γ Λ) (n : ℕ) : Option (Cfg Γ Λ) :=
    (Option.bind · (step M))^[n] config

@[simp]
lemma multiStep_zero (M : Machine Γ Λ) (config : Cfg Γ Λ) : M.multiStep config 0 = some config :=
  rfl

@[simp]
lemma multiStep_one (M : Machine Γ Λ) (config : Cfg Γ Λ) : M.multiStep config 1 = M.step config :=
  rfl

@[simp]
lemma multiStep_succ (M : Machine Γ Λ) (config : Cfg Γ Λ) (n : ℕ) :
    M.multiStep config (n + 1) = Option.bind (M.multiStep config n) M.step := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

@[simp]
lemma multiStep_eq_none_mono {M : Machine Γ Λ} {config : Cfg Γ Λ} {m n : ℕ}
    (H : M.multiStep config n = none) (hnm : n ≤ m) :
    M.multiStep config m = none := by
  induction hnm with
  | refl => exact H
  | @step m hnm H =>
    rw [multiStep_succ, H]
    rfl

variable {Γ Λ : Type*} [Inhabited Λ] [Inhabited Γ]
variable (M : Machine Γ Λ)

/-- `M.IsHaltingInput l` is the predicate that `M` is a halting configuration for `M`. -/
def IsHaltingInput (l : List Γ) : Prop := (eval M l).Dom

/-- `M.HaltsAtConfiguration s` is the predicate that `M` is a halting configuration for `M`. -/
def IsHaltingConfiguration (s : Cfg Γ Λ) : Prop := (step M s).isNone

/-- The property that a Turing Machine `M` eventually halts when starting from an empty tape. -/
class IsHalting : Prop where
  halts : M.IsHaltingInput []

/-- The predicate that a machine starting at configuration `s` stops after at most `n` steps. -/
def HaltsAfter (s : Cfg Γ Λ) (n : ℕ) : Prop :=
  M.multiStep s (n+1) = none

lemma haltsAfter_zero_iff (s : Cfg Γ Λ) :
    HaltsAfter M s 0 ↔ step M s = none := by
  rw [HaltsAfter, multiStep, Function.iterate_one, Option.bind_some]

lemma isHalting_iff_exists_haltsAt : IsHalting M ↔ ∃ n, M.HaltsAfter (init []) n :=
  ⟨fun _ ↦ eval_dom_iff.mpr IsHalting.halts, fun H ↦ ⟨eval_dom_iff.mp H⟩⟩

noncomputable def haltingNumber : ENat :=
  sInf {(n : ENat) | (n : ℕ) (_ : HaltsAfter M (init []) n) }

theorem haltingNumber_def (n : ℕ) (hn : ∃ a, M.multiStep (init []) n = some a)
    (ha' : M.multiStep (init []) (n + 1) = none) :
    M.haltingNumber = n := by
  refine IsGLB.sInf_eq (IsLeast.isGLB ⟨⟨n, by rwa [HaltsAfter], rfl⟩, ?_⟩)
  rintro m ⟨k, hk, rfl⟩
  by_contra! hkn
  have hkn : k < n := by exact_mod_cast hkn
  have hnone := multiStep_eq_none_mono hk (Nat.succ_le_of_lt hkn)
  obtain ⟨c, hc⟩ := hn
  simp [hc] at hnone

end Machine

end BusyBeaver

end Turing

open Turing BusyBeaver

namespace BusyBeaver

structure Candidate (n : ℕ) where
  Γ : Type
  Λ : Type
  Γ_fintype : Fintype Γ
  Γ_card : Fintype.card Γ = 2
  Γ_inhabited : Inhabited Γ
  Λ_fintype : Fintype Λ
  Λ_card : Fintype.card Λ = n
  Λ_inhabited : Inhabited Λ
  M : Machine Γ Λ
  M_isHalting : M.IsHalting

instance {n : ℕ} {M : Candidate n} : Fintype M.Γ := M.Γ_fintype
instance {n : ℕ} {M : Candidate n} : Fintype M.Λ := M.Λ_fintype
instance {n : ℕ} {M : Candidate n} : Inhabited M.Γ := M.Γ_inhabited
instance {n : ℕ} {M : Candidate n} : Inhabited M.Λ := M.Λ_inhabited

/--
`BB(n)` is the `n`-th Busy Beaver number.
*This is the maximum shifts function*, not the "number of ones function"
-/
noncomputable def BB (n : ℕ) : ℕ :=
  sSup { N | ∃ C : Candidate n, C.M.haltingNumber = N}


section BB3Proof

private def bb3_pointedMap {Γ₁ Γ₂ : Type*} [Inhabited Γ₁] [Inhabited Γ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default) : PointedMap Γ₁ Γ₂ where
  f := eΓ
  map_pt' := heΓ

private lemma bb3_listBlank_cons_map {Γ₁ Γ₂ : Type*} [Inhabited Γ₁] [Inhabited Γ₂]
    (f : PointedMap Γ₁ Γ₂) (a : Γ₁) (l : ListBlank Γ₁) :
    (l.cons a).map f = (l.map f).cons (f a) := by
  induction l using ListBlank.induction_on with
  | h l => rfl

private lemma bb3_listBlank_head_map {Γ₁ Γ₂ : Type*} [Inhabited Γ₁] [Inhabited Γ₂]
    (f : PointedMap Γ₁ Γ₂) (l : ListBlank Γ₁) :
    (l.map f).head = f l.head := by
  induction l using ListBlank.induction_on with
  | h l =>
    cases l with
    | nil => exact f.map_pt.symm
    | cons a l => rfl

private lemma bb3_listBlank_tail_map {Γ₁ Γ₂ : Type*} [Inhabited Γ₁] [Inhabited Γ₂]
    (f : PointedMap Γ₁ Γ₂) (l : ListBlank Γ₁) :
    (l.map f).tail = l.tail.map f := by
  induction l using ListBlank.induction_on with
  | h l =>
    cases l with
    | nil => rfl
    | cons a l => rfl

private def bb3_mapTape {Γ₁ Γ₂ : Type*} [Inhabited Γ₁] [Inhabited Γ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default) (T : Tape Γ₁) : Tape Γ₂ where
  head := eΓ T.head
  left := T.left.map (bb3_pointedMap eΓ heΓ)
  right := T.right.map (bb3_pointedMap eΓ heΓ)

private lemma bb3_mapTape_move {Γ₁ Γ₂ : Type*} [Inhabited Γ₁] [Inhabited Γ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default) (T : Tape Γ₁) (d : Dir) :
    (bb3_mapTape eΓ heΓ T).move d = bb3_mapTape eΓ heΓ (T.move d) := by
  cases d <;> simp [bb3_mapTape, Tape.move, bb3_pointedMap]

private def bb3_mapCfg {Γ₁ Γ₂ Λ₁ Λ₂ : Type*}
    [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default)
    (eΛ : Λ₁ ≃ Λ₂) (c : Cfg Γ₁ Λ₁) : Cfg Γ₂ Λ₂ :=
  ⟨c.q.map eΛ, bb3_mapTape eΓ heΓ c.tape⟩

private def bb3_mapMachine {Γ₁ Γ₂ Λ₁ Λ₂ : Type*}
    [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
    (eΓ : Γ₁ ≃ Γ₂) (eΛ : Λ₁ ≃ Λ₂) (M : Machine Γ₁ Λ₁) : Machine Γ₂ Λ₂ :=
  fun q a => (M (eΛ.symm q) (eΓ.symm a)).map fun ⟨q', s⟩ =>
    ⟨q'.map eΛ, ⟨eΓ s.symbol, s.dir⟩⟩

private lemma bb3_step_mapMachine {Γ₁ Γ₂ Λ₁ Λ₂ : Type*}
    [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default)
    (eΛ : Λ₁ ≃ Λ₂) (M : Machine Γ₁ Λ₁) (c : Cfg Γ₁ Λ₁) :
    (bb3_mapMachine eΓ eΛ M).step (bb3_mapCfg eΓ heΓ eΛ c) =
      (M.step c).map (bb3_mapCfg eΓ heΓ eΛ) := by
  cases c with
  | mk q T =>
    cases q with
    | none => rfl
    | some q =>
      simp only [bb3_mapCfg, bb3_mapMachine, Machine.step, Option.map_some,
        bb3_mapTape, Equiv.symm_apply_apply]
      cases h : M q T.head with
      | none => rfl
      | some p =>
        obtain ⟨q', s⟩ := p
        cases s with
        | write a d =>
          simp only [Option.map_some, bb3_mapCfg]
          congr 2
          exact bb3_mapTape_move eΓ heΓ (T.write a) d

private lemma bb3_multiStep_mapMachine {Γ₁ Γ₂ Λ₁ Λ₂ : Type*}
    [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default)
    (eΛ : Λ₁ ≃ Λ₂) (M : Machine Γ₁ Λ₁) (c : Cfg Γ₁ Λ₁) (k : ℕ) :
    (bb3_mapMachine eΓ eΛ M).multiStep (bb3_mapCfg eΓ heΓ eΛ c) k =
      (M.multiStep c k).map (bb3_mapCfg eΓ heΓ eΛ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Machine.multiStep_succ, ih]
    cases M.multiStep c k with
    | none => rfl
    | some c' =>
      simpa using bb3_step_mapMachine eΓ heΓ eΛ M c'

private lemma bb3_mapCfg_init {Γ₁ Γ₂ Λ₁ Λ₂ : Type*}
    [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default)
    (eΛ : Λ₁ ≃ Λ₂) (heΛ : eΛ default = default) :
    bb3_mapCfg eΓ heΓ eΛ (Machine.init ([] : List Γ₁)) = Machine.init ([] : List Γ₂) := by
  apply Cfg.ext
  · simp [bb3_mapCfg, Machine.init, heΛ]
  · simp only [bb3_mapCfg, bb3_mapTape, Machine.init, Tape.mk₁, Tape.mk₂]
    congr 1

private lemma bb3_haltingNumber_mapMachine {Γ₁ Γ₂ Λ₁ Λ₂ : Type*}
    [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default)
    (eΛ : Λ₁ ≃ Λ₂) (heΛ : eΛ default = default)
    (M : Machine Γ₁ Λ₁) :
    (bb3_mapMachine eΓ eΛ M).haltingNumber = M.haltingNumber := by
  unfold Machine.haltingNumber
  congr 1; ext x
  simp only [Set.mem_ofPred_eq, Machine.HaltsAfter]
  have hinit := bb3_mapCfg_init eΓ heΓ eΛ heΛ
  simp_rw [← hinit, bb3_multiStep_mapMachine, Option.map_eq_none_iff]

private lemma bb3_isHalting_mapMachine {Γ₁ Γ₂ Λ₁ Λ₂ : Type*}
    [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default)
    (eΛ : Λ₁ ≃ Λ₂) (heΛ : eΛ default = default)
    (M : Machine Γ₁ Λ₁) :
    (bb3_mapMachine eΓ eΛ M).IsHalting ↔ M.IsHalting := by
  simp_rw [Machine.isHalting_iff_exists_haltsAt, Machine.HaltsAfter]
  have hinit := bb3_mapCfg_init eΓ heΓ eΛ heΛ
  simp_rw [← hinit, bb3_multiStep_mapMachine, Option.map_eq_none_iff]

private theorem bb3_exists_pointed_equiv_bool {α : Type*} [Fintype α] [Inhabited α]
    (hcard : Fintype.card α = 2) :
    ∃ e : α ≃ Bool, e default = false := by
  classical
  have hcard' : Fintype.card α = Fintype.card Bool := by simpa using hcard
  let e₀ : α ≃ Bool := Fintype.equivOfCardEq hcard'
  refine ⟨e₀.trans (Equiv.swap (e₀ default) false), ?_⟩
  simp

private theorem bb3_exists_pointed_equiv_fin3 {α : Type*} [Fintype α] [Inhabited α]
    (hcard : Fintype.card α = 3) :
    ∃ e : α ≃ Fin 3, e default = 0 := by
  classical
  let e₀ : α ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  refine ⟨e₀.trans (Equiv.swap (e₀ default) 0), ?_⟩
  simp

private def flipDir : Dir → Dir
  | .left => .right
  | .right => .left

private def flipTape {Γ : Type*} [Inhabited Γ] (T : Tape Γ) : Tape Γ where
  head := T.head
  left := T.right
  right := T.left

private lemma flipTape_move {Γ : Type*} [Inhabited Γ] (T : Tape Γ) (d : Dir) :
    (flipTape T).move (flipDir d) = flipTape (T.move d) := by
  cases d <;> rfl

private def flipCfg {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] (c : Cfg Γ Λ) : Cfg Γ Λ :=
  ⟨c.q, flipTape c.tape⟩

private def flipMachine {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) : Machine Γ Λ :=
  fun q a => (M q a).map fun ⟨q', s⟩ => ⟨q', ⟨s.symbol, flipDir s.dir⟩⟩

private lemma step_flipMachine {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (c : Cfg Γ Λ) :
    (flipMachine M).step (flipCfg c) = (M.step c).map flipCfg := by
  cases c with
  | mk q T =>
    cases q with
    | none => rfl
    | some q =>
      simp only [flipCfg, flipMachine, Machine.step, flipTape]
      cases h : M q T.head with
      | none => rfl
      | some p =>
        obtain ⟨q', s⟩ := p
        cases s with
        | write a d =>
          simp only [Option.map_some, flipCfg]
          congr 2
          exact flipTape_move (T.write a) d

private lemma multiStep_flipMachine {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (c : Cfg Γ Λ) (k : ℕ) :
    (flipMachine M).multiStep (flipCfg c) k = (M.multiStep c k).map flipCfg := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Machine.multiStep_succ, ih]
    cases M.multiStep c k with
    | none => rfl
    | some c' => simpa using step_flipMachine M c'

private lemma flipCfg_init {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] :
    flipCfg (Machine.init ([] : List Γ) : Cfg Γ Λ) = Machine.init [] := by
  apply Cfg.ext <;> rfl

private lemma isHalting_flipMachine {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) : (flipMachine M).IsHalting ↔ M.IsHalting := by
  simp_rw [Machine.isHalting_iff_exists_haltsAt, Machine.HaltsAfter]
  refine exists_congr fun n => ?_
  conv_lhs => rw [← flipCfg_init (Γ := Γ) (Λ := Λ), multiStep_flipMachine, Option.map_eq_none_iff]

/-! ### Zipper-tape operational semantics and verified proof-tree checker -/

private structure Act where
  w : Bool
  d : Dir
  ns : Fin 3
  deriving DecidableEq

private structure PTM where
  t00 : Option Act
  t01 : Option Act
  t10 : Option Act
  t11 : Option Act
  t20 : Option Act
  t21 : Option Act

private def PTM.get (P : PTM) (st : Fin 3) (c : Bool) : Option Act :=
  match st, c with
  | ⟨0, _⟩, false => P.t00
  | ⟨0, _⟩, true  => P.t01
  | ⟨1, _⟩, false => P.t10
  | ⟨1, _⟩, true  => P.t11
  | ⟨2, _⟩, false => P.t20
  | ⟨2, _⟩, true  => P.t21

private def PTM.set (P : PTM) (st : Fin 3) (c : Bool) (a : Act) : PTM :=
  match st, c with
  | ⟨0, _⟩, false => { P with t00 := some a }
  | ⟨0, _⟩, true  => { P with t01 := some a }
  | ⟨1, _⟩, false => { P with t10 := some a }
  | ⟨1, _⟩, true  => { P with t11 := some a }
  | ⟨2, _⟩, false => { P with t20 := some a }
  | ⟨2, _⟩, true  => { P with t21 := some a }

private def PTM.Matches (P : PTM) (M : Machine Bool (Fin 3)) : Prop :=
  ∀ (st : Fin 3) (c : Bool) (a : Act),
    P.get st c = some a → M st c = some (some a.ns, Stmt.write a.w a.d)

private lemma PTM.matches_set {P : PTM} {M : Machine Bool (Fin 3)}
    (hM : P.Matches M) (st : Fin 3) (c : Bool) (a : Act)
    (ha : M st c = some (some a.ns, Stmt.write a.w a.d)) :
    (P.set st c a).Matches M := by
  intro st' c' a' hget
  fin_cases st <;> fin_cases st' <;> cases c <;> cases c' <;>
    dsimp only [PTM.set, PTM.get] at hget
  all_goals first
    | (cases hget; exact ha)
    | exact hM _ _ _ hget

private def PTM.allOtherSome (P : PTM) (st : Fin 3) (c : Bool) : Bool :=
  match st, c with
  | ⟨0, _⟩, false => P.t01.isSome && P.t10.isSome && P.t11.isSome && P.t20.isSome && P.t21.isSome
  | ⟨0, _⟩, true  => P.t00.isSome && P.t10.isSome && P.t11.isSome && P.t20.isSome && P.t21.isSome
  | ⟨1, _⟩, false => P.t00.isSome && P.t01.isSome && P.t11.isSome && P.t20.isSome && P.t21.isSome
  | ⟨1, _⟩, true  => P.t00.isSome && P.t01.isSome && P.t10.isSome && P.t20.isSome && P.t21.isSome
  | ⟨2, _⟩, false => P.t00.isSome && P.t01.isSome && P.t10.isSome && P.t11.isSome && P.t21.isSome
  | ⟨2, _⟩, true  => P.t00.isSome && P.t01.isSome && P.t10.isSome && P.t11.isSome && P.t20.isSome

private lemma not_isHalting_of_all_some (M : Machine Bool (Fin 3))
    (hall : ∀ (st : Fin 3) (c : Bool), ∃ q' s, M st c = some (some q', s)) :
    ¬ M.IsHalting := by
  intro hH
  rw [Machine.isHalting_iff_exists_haltsAt] at hH
  obtain ⟨n, hn⟩ := hH
  have hstep : ∀ k, ∃ q T, M.multiStep (Machine.init []) k = some ⟨some q, T⟩ := by
    intro k
    induction k with
    | zero => exact ⟨0, Tape.mk₁ [], rfl⟩
    | succ k ih =>
      obtain ⟨q, T, hk⟩ := ih
      obtain ⟨q', ⟨w, d⟩, hM⟩ := hall q T.head
      refine ⟨q', (T.write w).move d, ?_⟩
      simp [Machine.multiStep_succ, hk, Machine.step, hM]
  obtain ⟨q, T, hq⟩ := hstep (n + 1)
  rw [Machine.HaltsAfter, hq] at hn
  cases hn

private lemma PTM.allOtherSome_not_halting {P : PTM} {M : Machine Bool (Fin 3)}
    (hM : P.Matches M) (st : Fin 3) (c : Bool) (h5 : P.allOtherSome st c = true)
    (ns : Fin 3) (s : Stmt Bool) (hcur : M st c = some (some ns, s)) :
    ¬ M.IsHalting := by
  apply not_isHalting_of_all_some M
  intro st' c'
  by_cases heq : st' = st ∧ c' = c
  · rcases heq with ⟨rfl, rfl⟩
    exact ⟨ns, s, hcur⟩
  · have hsome : (P.get st' c').isSome = true := by
      fin_cases st <;> cases c <;> fin_cases st' <;> cases c' <;>
        simp_all [PTM.allOtherSome, PTM.get]
    rcases Option.isSome_iff_exists.mp hsome with ⟨a, ha⟩
    exact ⟨a.ns, Stmt.write a.w a.d, hM st' c' a ha⟩

private structure ZCfg where
  st : Fin 3
  L : List Bool
  c : Bool
  R : List Bool
  deriving DecidableEq

private def ZCfg.init : ZCfg := ⟨0, [], false, []⟩

private def ZCfg.toCfg (z : ZCfg) : Cfg Bool (Fin 3) :=
  ⟨some z.st, ⟨z.c, ListBlank.mk z.L, ListBlank.mk z.R⟩⟩

private lemma ZCfg.toCfg_init : ZCfg.init.toCfg = Machine.init [] := by
  apply Cfg.ext
  · rfl
  · rfl

private def zstep (P : PTM) (z : ZCfg) : Option ZCfg :=
  match P.get z.st z.c with
  | none => none
  | some a =>
    match a.d with
    | .right =>
      match z.R with
      | [] => some ⟨a.ns, a.w :: z.L, false, []⟩
      | r :: rs => some ⟨a.ns, a.w :: z.L, r, rs⟩
    | .left =>
      match z.L with
      | [] => some ⟨a.ns, [], false, a.w :: z.R⟩
      | l :: ls => some ⟨a.ns, ls, l, a.w :: z.R⟩

private def zmultiStep (P : PTM) : ZCfg → ℕ → Option ZCfg
  | z, 0 => some z
  | z, n + 1 => (zstep P z).bind (fun z' => zmultiStep P z' n)

private lemma zstep_sound {P : PTM} {M : Machine Bool (Fin 3)}
    (hM : P.Matches M) {z z' : ZCfg} (h : zstep P z = some z') :
    M.step z.toCfg = some z'.toCfg := by
  unfold zstep at h
  cases hg : P.get z.st z.c with
  | none => simp [hg] at h
  | some a =>
    rw [hg] at h; dsimp only at h
    have hMa := hM z.st z.c a hg
    cases hd : a.d with
    | right =>
      rw [hd] at h hMa; dsimp only at h
      cases hR : z.R with
      | nil =>
        rw [hR] at h; cases h
        simp only [ZCfg.toCfg, Machine.step, hMa, Option.map_some, Tape.write, Tape.move, hR]
        rfl
      | cons r rs =>
        rw [hR] at h; cases h
        simp only [ZCfg.toCfg, Machine.step, hMa, Option.map_some, Tape.write, Tape.move, hR]
        rfl
    | left =>
      rw [hd] at h hMa; dsimp only at h
      cases hL : z.L with
      | nil =>
        rw [hL] at h; cases h
        simp only [ZCfg.toCfg, Machine.step, hMa, Option.map_some, Tape.write, Tape.move, hL]
        rfl
      | cons l ls =>
        rw [hL] at h; cases h
        simp only [ZCfg.toCfg, Machine.step, hMa, Option.map_some, Tape.write, Tape.move, hL]
        rfl

private lemma multiStep_add {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (c : Cfg Γ Λ) (m n : ℕ) :
    M.multiStep c (m + n) = (M.multiStep c m).bind (fun c' => M.multiStep c' n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, Machine.multiStep_zero]
    cases M.multiStep c m <;> rfl
  | succ n ih =>
    rw [← Nat.add_assoc, Machine.multiStep_succ, ih]
    cases M.multiStep c m with
    | none => rfl
    | some c' => simp [Machine.multiStep_succ]

private lemma zmultiStep_sound {P : PTM} {M : Machine Bool (Fin 3)}
    (hM : P.Matches M) (n : ℕ) {z z' : ZCfg} (h : zmultiStep P z n = some z') :
    M.multiStep z.toCfg n = some z'.toCfg := by
  induction n generalizing z with
  | zero =>
    simp [zmultiStep] at h; subst h; rfl
  | succ n ih =>
    simp only [zmultiStep] at h
    cases hs : zstep P z with
    | none => simp [hs] at h
    | some z₁ =>
      rw [hs, Option.bind_some] at h
      have h1 := zstep_sound hM hs
      have h2 := ih h
      have hadd := multiStep_add M z.toCfg 1 n
      rw [Nat.add_comm] at hadd
      rw [hadd, Machine.multiStep_one, h1, Option.bind_some, h2]

private def trim : List Bool → List Bool
  | [] => []
  | b :: bs =>
    match trim bs with
    | [] => if b then [true] else []
    | ts => b :: ts

private lemma listBlank_cons_false_nil :
    (ListBlank.mk ([] : List Bool)).cons false = ListBlank.mk ([] : List Bool) := by
  change ListBlank.mk [false] = ListBlank.mk []
  ext i
  cases i <;> rfl

private lemma listBlank_mk_trim (l : List Bool) :
    ListBlank.mk (trim l) = ListBlank.mk l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    change ListBlank.mk (match trim bs with | [] => if b then [true] else [] | ts => b :: ts) =
      (ListBlank.mk bs).cons b
    rw [← ih]
    cases trim bs with
    | nil =>
      cases b with
      | false =>
        change ListBlank.mk ([] : List Bool) = (ListBlank.mk ([] : List Bool)).cons false
        exact listBlank_cons_false_nil.symm
      | true => rfl
    | cons t ts => rfl

private lemma toCfg_eq_of_trim {z₁ z₂ : ZCfg}
    (hst : z₁.st = z₂.st) (hc : z₁.c = z₂.c)
    (hL : trim z₁.L = trim z₂.L) (hR : trim z₁.R = trim z₂.R) :
    z₁.toCfg = z₂.toCfg := by
  apply Cfg.ext
  · simp [ZCfg.toCfg, hst]
  · simp only [ZCfg.toCfg]
    congr 1
    · rw [← listBlank_mk_trim z₁.L, ← listBlank_mk_trim z₂.L, hL]
    · rw [← listBlank_mk_trim z₁.R, ← listBlank_mk_trim z₂.R, hR]

private lemma not_isHalting_of_cycle {M : Machine Bool (Fin 3)} {s p : ℕ}
    (hp : 0 < p) {c : Cfg Bool (Fin 3)}
    (hs : M.multiStep (Machine.init []) s = some c)
    (hcyc : M.multiStep c p = some c) :
    ¬ M.IsHalting := by
  have hloop : ∀ k, M.multiStep c (k * p) = some c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, multiStep_add, ih, Option.bind_some, hcyc]
  intro hH
  rw [Machine.isHalting_iff_exists_haltsAt] at hH
  obtain ⟨n, hn⟩ := hH
  have hle : n + 1 ≤ s + (n + 1) * p := by
    have : n + 1 ≤ (n + 1) * p := Nat.le_mul_of_pos_right _ hp
    omega
  have hnone := Machine.multiStep_eq_none_mono hn hle
  rw [multiStep_add, hs, Option.bind_some, hloop] at hnone
  cases hnone

private def padPrefix : List Bool → ℕ → List Bool
  | _, 0 => []
  | [], n + 1 => false :: padPrefix [] n
  | b :: bs, n + 1 => b :: padPrefix bs n

private lemma listBlank_mk_padPrefix_append (l : List Bool) (n : ℕ) :
    ListBlank.mk (padPrefix l n ++ l.drop n) = ListBlank.mk l := by
  induction n generalizing l with
  | zero => simp [padPrefix]
  | succ n ih =>
    cases l with
    | nil =>
      simp only [padPrefix, List.drop_nil, List.cons_append]
      change (ListBlank.mk (padPrefix [] n ++ [])).cons false = ListBlank.mk []
      rw [show (padPrefix [] n ++ []) = padPrefix [] n ++ ([] : List Bool).drop n by simp, ih]
      exact listBlank_cons_false_nil
    | cons b bs =>
      simp only [padPrefix, List.drop_succ_cons, List.cons_append]
      change (ListBlank.mk (padPrefix bs n ++ bs.drop n)).cons b = (ListBlank.mk bs).cons b
      rw [ih]

private def zstepNoL (P : PTM) (z : ZCfg) : Option ZCfg :=
  match P.get z.st z.c with
  | none => none
  | some a =>
    match a.d with
    | .right =>
      match z.R with
      | [] => some ⟨a.ns, a.w :: z.L, false, []⟩
      | r :: rs => some ⟨a.ns, a.w :: z.L, r, rs⟩
    | .left =>
      match z.L with
      | [] => none
      | l :: ls => some ⟨a.ns, ls, l, a.w :: z.R⟩

private def zmultiStepNoL (P : PTM) : ZCfg → ℕ → Option ZCfg
  | z, 0 => some z
  | z, n + 1 => (zstepNoL P z).bind (fun z' => zmultiStepNoL P z' n)

private lemma zstepNoL_append {P : PTM} {st st' : Fin 3} {L L' R R' : List Bool} {c c' : Bool}
    (h : zstepNoL P ⟨st, L, c, R⟩ = some ⟨st', L', c', R'⟩) (Lext : List Bool) :
    zstep P ⟨st, L ++ Lext, c, R⟩ = some ⟨st', L' ++ Lext, c', R'⟩ := by
  unfold zstepNoL at h
  unfold zstep
  cases hg : P.get st c with
  | none => simp [hg] at h
  | some a =>
    rw [hg] at h; dsimp only at h ⊢
    cases hd : a.d with
    | right =>
      rw [hd] at h; dsimp only at h ⊢
      cases R with
      | nil => simp at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
      | cons r rs => simp at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
    | left =>
      rw [hd] at h; dsimp only at h ⊢
      cases L with
      | nil => simp at h
      | cons l ls => simp at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private lemma zmultiStepNoL_append {P : PTM} (p : ℕ)
    {st st' : Fin 3} {L L' R R' : List Bool} {c c' : Bool}
    (h : zmultiStepNoL P ⟨st, L, c, R⟩ p = some ⟨st', L', c', R'⟩) (Lext : List Bool) :
    zmultiStep P ⟨st, L ++ Lext, c, R⟩ p = some ⟨st', L' ++ Lext, c', R'⟩ := by
  induction p generalizing st L c R with
  | zero =>
    simp [zmultiStepNoL] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [zmultiStepNoL] at h
    cases hs : zstepNoL P ⟨st, L, c, R⟩ with
    | none => simp [hs] at h
    | some z₁ =>
      rw [hs, Option.bind_some] at h
      rcases z₁ with ⟨st₁, L₁, c₁, R₁⟩
      have h1 := zstepNoL_append hs Lext
      simp only [zmultiStep, h1, Option.bind_some]
      exact ih h

private def zstepNoR (P : PTM) (z : ZCfg) : Option ZCfg :=
  match P.get z.st z.c with
  | none => none
  | some a =>
    match a.d with
    | .right =>
      match z.R with
      | [] => none
      | r :: rs => some ⟨a.ns, a.w :: z.L, r, rs⟩
    | .left =>
      match z.L with
      | [] => some ⟨a.ns, [], false, a.w :: z.R⟩
      | l :: ls => some ⟨a.ns, ls, l, a.w :: z.R⟩

private def zmultiStepNoR (P : PTM) : ZCfg → ℕ → Option ZCfg
  | z, 0 => some z
  | z, n + 1 => (zstepNoR P z).bind (fun z' => zmultiStepNoR P z' n)

private lemma zstepNoR_append {P : PTM} {st st' : Fin 3} {L L' R R' : List Bool} {c c' : Bool}
    (h : zstepNoR P ⟨st, L, c, R⟩ = some ⟨st', L', c', R'⟩) (Rext : List Bool) :
    zstep P ⟨st, L, c, R ++ Rext⟩ = some ⟨st', L', c', R' ++ Rext⟩ := by
  unfold zstepNoR at h
  unfold zstep
  cases hg : P.get st c with
  | none => simp [hg] at h
  | some a =>
    rw [hg] at h; dsimp only at h ⊢
    cases hd : a.d with
    | right =>
      rw [hd] at h; dsimp only at h ⊢
      cases R with
      | nil => simp at h
      | cons r rs => simp at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
    | left =>
      rw [hd] at h; dsimp only at h ⊢
      cases L with
      | nil => simp at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
      | cons l ls => simp at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private lemma zmultiStepNoR_append {P : PTM} (p : ℕ)
    {st st' : Fin 3} {L L' R R' : List Bool} {c c' : Bool}
    (h : zmultiStepNoR P ⟨st, L, c, R⟩ p = some ⟨st', L', c', R'⟩) (Rext : List Bool) :
    zmultiStep P ⟨st, L, c, R ++ Rext⟩ p = some ⟨st', L', c', R' ++ Rext⟩ := by
  induction p generalizing st L c R with
  | zero =>
    simp [zmultiStepNoR] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [zmultiStepNoR] at h
    cases hs : zstepNoR P ⟨st, L, c, R⟩ with
    | none => simp [hs] at h
    | some z₁ =>
      rw [hs, Option.bind_some] at h
      rcases z₁ with ⟨st₁, L₁, c₁, R₁⟩
      have h1 := zstepNoR_append hs Rext
      simp only [zmultiStep, h1, Option.bind_some]
      exact ih h

/-! ### CTL (Closed Tape Language / 6-state DFA invariant) decider -/

private structure V6 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α

private def V6.get {α : Type} (v : V6 α) : Fin 6 → α
  | ⟨0, _⟩ => v.a0
  | ⟨1, _⟩ => v.a1
  | ⟨2, _⟩ => v.a2
  | ⟨3, _⟩ => v.a3
  | ⟨4, _⟩ => v.a4
  | ⟨5, _⟩ => v.a5

private structure V3 (α : Type) where
  a0 : α
  a1 : α
  a2 : α

private def V3.get {α : Type} (v : V3 α) : Fin 3 → α
  | ⟨0, _⟩ => v.a0
  | ⟨1, _⟩ => v.a1
  | ⟨2, _⟩ => v.a2

private structure V2 (α : Type) where
  f : α
  t : α

private def V2.get {α : Type} (v : V2 α) : Bool → α
  | false => v.f
  | true  => v.t

private abbrev CTLInv := V3 (V6 (V2 (V6 Bool)))

private def CTLInv.get (inv : CTLInv) (st : Fin 3) (qL : Fin 6) (c : Bool) (qR : Fin 6) : Bool :=
  V6.get (V2.get (V6.get (V3.get inv st) qL) c) qR

private def dfaTable (idx : Fin 13) (q : Fin 6) (b : Bool) : Fin 6 :=
  match idx, q, b with
  -- 0: any1
  | ⟨0, _⟩, ⟨0, _⟩, false => 0 | ⟨0, _⟩, ⟨0, _⟩, true => 1
  | ⟨0, _⟩, _, _ => 1
  -- 1: 0s1s
  | ⟨1, _⟩, ⟨0, _⟩, false => 0 | ⟨1, _⟩, ⟨0, _⟩, true => 1
  | ⟨1, _⟩, ⟨1, _⟩, false => 2 | ⟨1, _⟩, ⟨1, _⟩, true => 1
  | ⟨1, _⟩, _, _ => 2
  -- 2: last1
  | ⟨2, _⟩, ⟨0, _⟩, false => 0 | ⟨2, _⟩, ⟨0, _⟩, true => 1
  | ⟨2, _⟩, _, false => 2 | ⟨2, _⟩, _, true => 1
  -- 3: last2
  | ⟨3, _⟩, ⟨0, _⟩, false => 0 | ⟨3, _⟩, ⟨0, _⟩, true => 1
  | ⟨3, _⟩, ⟨1, _⟩, false => 3 | ⟨3, _⟩, ⟨1, _⟩, true => 2
  | ⟨3, _⟩, ⟨2, _⟩, false => 3 | ⟨3, _⟩, ⟨2, _⟩, true => 2
  | ⟨3, _⟩, ⟨3, _⟩, false => 5 | ⟨3, _⟩, ⟨3, _⟩, true => 4
  | ⟨3, _⟩, ⟨4, _⟩, false => 3 | ⟨3, _⟩, ⟨4, _⟩, true => 2
  | ⟨3, _⟩, ⟨5, _⟩, false => 5 | ⟨3, _⟩, ⟨5, _⟩, true => 4
  -- 4: alt10
  | ⟨4, _⟩, ⟨0, _⟩, false => 0 | ⟨4, _⟩, ⟨0, _⟩, true => 1
  | ⟨4, _⟩, ⟨1, _⟩, false => 2 | ⟨4, _⟩, ⟨1, _⟩, true => 3
  | ⟨4, _⟩, ⟨2, _⟩, false => 3 | ⟨4, _⟩, ⟨2, _⟩, true => 1
  | ⟨4, _⟩, _, _ => 3
  -- 5: 0s1s0
  | ⟨5, _⟩, ⟨0, _⟩, false => 0 | ⟨5, _⟩, ⟨0, _⟩, true => 1
  | ⟨5, _⟩, ⟨1, _⟩, false => 3 | ⟨5, _⟩, ⟨1, _⟩, true => 2
  | ⟨5, _⟩, ⟨2, _⟩, false => 3 | ⟨5, _⟩, ⟨2, _⟩, true => 2
  | ⟨5, _⟩, _, _ => 4
  -- 6: 0s1_0s
  | ⟨6, _⟩, ⟨0, _⟩, false => 0 | ⟨6, _⟩, ⟨0, _⟩, true => 1
  | ⟨6, _⟩, ⟨1, _⟩, false => 2 | ⟨6, _⟩, ⟨1, _⟩, true => 3
  | ⟨6, _⟩, ⟨2, _⟩, false => 2 | ⟨6, _⟩, ⟨2, _⟩, true => 3
  | ⟨6, _⟩, _, _ => 3
  -- 7: par1
  | ⟨7, _⟩, ⟨0, _⟩, false => 0 | ⟨7, _⟩, ⟨0, _⟩, true => 1
  | ⟨7, _⟩, ⟨1, _⟩, false => 1 | ⟨7, _⟩, ⟨1, _⟩, true => 2
  | ⟨7, _⟩, ⟨2, _⟩, false => 2 | ⟨7, _⟩, ⟨2, _⟩, true => 1
  | ⟨7, _⟩, _, _ => 2
  -- 8: 0s11_alt
  | ⟨8, _⟩, ⟨0, _⟩, false => 0 | ⟨8, _⟩, ⟨0, _⟩, true => 1
  | ⟨8, _⟩, ⟨1, _⟩, false => 2 | ⟨8, _⟩, ⟨1, _⟩, true => 3
  | ⟨8, _⟩, ⟨2, _⟩, false => 4 | ⟨8, _⟩, ⟨2, _⟩, true => 1
  | ⟨8, _⟩, ⟨3, _⟩, false => 4 | ⟨8, _⟩, ⟨3, _⟩, true => 3
  | ⟨8, _⟩, _, _ => 4
  -- 9: 0s_even1
  | ⟨9, _⟩, ⟨0, _⟩, false => 0 | ⟨9, _⟩, ⟨0, _⟩, true => 1
  | ⟨9, _⟩, ⟨1, _⟩, false => 3 | ⟨9, _⟩, ⟨1, _⟩, true => 2
  | ⟨9, _⟩, ⟨2, _⟩, false => 3 | ⟨9, _⟩, ⟨2, _⟩, true => 1
  | ⟨9, _⟩, _, _ => 3
  -- 10: 0s1s_0_1s
  | ⟨10, _⟩, ⟨0, _⟩, false => 0 | ⟨10, _⟩, ⟨0, _⟩, true => 1
  | ⟨10, _⟩, ⟨1, _⟩, false => 3 | ⟨10, _⟩, ⟨1, _⟩, true => 2
  | ⟨10, _⟩, ⟨2, _⟩, false => 4 | ⟨10, _⟩, ⟨2, _⟩, true => 1
  | ⟨10, _⟩, _, _ => 5
  -- 11: blk_10_00
  | ⟨11, _⟩, ⟨0, _⟩, false => 0 | ⟨11, _⟩, ⟨0, _⟩, true => 1
  | ⟨11, _⟩, ⟨1, _⟩, false => 2 | ⟨11, _⟩, ⟨1, _⟩, true => 3
  | ⟨11, _⟩, ⟨2, _⟩, false => 1 | ⟨11, _⟩, ⟨2, _⟩, true => 1
  | ⟨11, _⟩, _, _ => 3
  -- 12: alt10_5
  | ⟨12, _⟩, ⟨0, _⟩, false => 0 | ⟨12, _⟩, ⟨0, _⟩, true => 1
  | ⟨12, _⟩, ⟨1, _⟩, false => 2 | ⟨12, _⟩, ⟨1, _⟩, true => 4
  | ⟨12, _⟩, ⟨2, _⟩, false => 4 | ⟨12, _⟩, ⟨2, _⟩, true => 3
  | ⟨12, _⟩, ⟨3, _⟩, false => 2 | ⟨12, _⟩, ⟨3, _⟩, true => 4
  | ⟨12, _⟩, _, _ => 4

private lemma dfaTable_zero_false (idx : Fin 13) : dfaTable idx 0 false = 0 := by
  fin_cases idx <;> rfl

private def evalDFA (idx : Fin 13) (l : List Bool) : Fin 6 :=
  l.foldr (fun b q => dfaTable idx q b) 0

private def allFin3 (f : Fin 3 → Bool) : Bool := f 0 && f 1 && f 2
private def allFin6 (f : Fin 6 → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5
private def allBool (f : Bool → Bool) : Bool := f false && f true

private lemma allFin3_iff (f : Fin 3 → Bool) : allFin3 f = true ↔ ∀ i, f i = true := by
  simp only [allFin3, Bool.and_eq_true]
  constructor
  · intro ⟨⟨h0, h1⟩, h2⟩ i; fin_cases i <;> assumption
  · intro h; exact ⟨⟨h 0, h 1⟩, h 2⟩

private lemma allFin6_iff (f : Fin 6 → Bool) : allFin6 f = true ↔ ∀ i, f i = true := by
  simp only [allFin6, Bool.and_eq_true]
  constructor
  · intro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ i; fin_cases i <;> assumption
  · intro h; exact ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩

private lemma allBool_iff (f : Bool → Bool) : allBool f = true ↔ ∀ b, f b = true := by
  simp only [allBool, Bool.and_eq_true]
  constructor
  · intro ⟨h0, h1⟩ b; cases b <;> assumption
  · intro h; exact ⟨h false, h true⟩

private def checkCTL (P : PTM) (iL iR : Fin 13) (t0 : ℕ) (inv : CTLInv) : Bool :=
  match zmultiStep P ZCfg.init t0 with
  | none => false
  | some z0 =>
    inv.get z0.st (evalDFA iL z0.L) z0.c (evalDFA iR z0.R) &&
    allFin3 fun st => allFin6 fun qL => allBool fun c => allFin6 fun qR =>
      if inv.get st qL c qR then
        match P.get st c with
        | none => false
        | some a =>
          match a.d with
          | .right =>
            let nqL := dfaTable iL qL a.w
            allFin6 fun nqR => allBool fun b =>
              if dfaTable iR nqR b == qR then inv.get a.ns nqL b nqR else true
          | .left =>
            let nqR := dfaTable iR qR a.w
            allFin6 fun nqL => allBool fun b =>
              if dfaTable iL nqL b == qL then inv.get a.ns nqL b nqR else true
      else true

private lemma checkCTL_sound {P : PTM} {M : Machine Bool (Fin 3)}
    (hM : P.Matches M) {iL iR : Fin 13} {t0 : ℕ} {inv : CTLInv}
    (hok : checkCTL P iL iR t0 inv = true) :
    ¬ M.IsHalting := by
  unfold checkCTL at hok
  cases hz0 : zmultiStep P ZCfg.init t0 with
  | none => simp [hz0] at hok
  | some z0 =>
    rw [hz0] at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨hinit_inv, hclosed⟩
    rw [allFin3_iff] at hclosed
    have hstep : ∀ z : ZCfg,
        inv.get z.st (evalDFA iL z.L) z.c (evalDFA iR z.R) = true →
        ∃ z', zstep P z = some z' ∧
          inv.get z'.st (evalDFA iL z'.L) z'.c (evalDFA iR z'.R) = true := by
      intro z hz
      have hc := hclosed z.st
      rw [allFin6_iff] at hc; have hc := hc (evalDFA iL z.L)
      rw [allBool_iff] at hc; have hc := hc z.c
      rw [allFin6_iff] at hc; have hc := hc (evalDFA iR z.R)
      simp only [hz, ↓reduceIte] at hc
      cases hg : P.get z.st z.c with
      | none => simp [hg] at hc
      | some a =>
        rw [hg] at hc; dsimp only at hc
        cases hd : a.d with
        | right =>
          rw [hd] at hc; dsimp only at hc
          rw [allFin6_iff] at hc
          cases hR : z.R with
          | nil =>
            refine ⟨⟨a.ns, a.w :: z.L, false, []⟩, ?_, ?_⟩
            · simp [zstep, hg, hd, hR]
            · have hc' := hc 0
              rw [allBool_iff] at hc'
              have hc'' := hc' false
              simp only [evalDFA, List.foldr, hR, dfaTable_zero_false, beq_self_eq_true, ↓reduceIte] at hc'' ⊢
              exact hc''
          | cons r rs =>
            refine ⟨⟨a.ns, a.w :: z.L, r, rs⟩, ?_, ?_⟩
            · simp [zstep, hg, hd, hR]
            · have hc' := hc (evalDFA iR rs)
              rw [allBool_iff] at hc'
              have hc'' := hc' r
              simp only [evalDFA, List.foldr, hR, beq_self_eq_true, ↓reduceIte] at hc'' ⊢
              exact hc''
        | left =>
          rw [hd] at hc; dsimp only at hc
          rw [allFin6_iff] at hc
          cases hL : z.L with
          | nil =>
            refine ⟨⟨a.ns, [], false, a.w :: z.R⟩, ?_, ?_⟩
            · simp [zstep, hg, hd, hL]
            · have hc' := hc 0
              rw [allBool_iff] at hc'
              have hc'' := hc' false
              simp only [evalDFA, List.foldr, hL, dfaTable_zero_false, beq_self_eq_true, ↓reduceIte] at hc'' ⊢
              exact hc''
          | cons l ls =>
            refine ⟨⟨a.ns, ls, l, a.w :: z.R⟩, ?_, ?_⟩
            · simp [zstep, hg, hd, hL]
            · have hc' := hc (evalDFA iL ls)
              rw [allBool_iff] at hc'
              have hc'' := hc' l
              simp only [evalDFA, List.foldr, hL, beq_self_eq_true, ↓reduceIte] at hc'' ⊢
              exact hc''
    have hforever : ∀ k, ∃ zk, zmultiStep P z0 k = some zk ∧
        inv.get zk.st (evalDFA iL zk.L) zk.c (evalDFA iR zk.R) = true := by
      intro k
      induction k with
      | zero => exact ⟨z0, rfl, hinit_inv⟩
      | succ k ih =>
        obtain ⟨zk, hzk, hinv⟩ := ih
        obtain ⟨zk', hstep', hinv'⟩ := hstep zk hinv
        refine ⟨zk', ?_, hinv'⟩
        -- zmultiStep P z0 (k + 1)
        have hcomp : ∀ (m : ℕ) (a b c : ZCfg),
            zmultiStep P a m = some b → zstep P b = some c → zmultiStep P a (m + 1) = some c := by
          intro m
          induction m with
          | zero =>
            intro a b c h1 h2
            simp [zmultiStep] at h1; subst h1
            simp [zmultiStep, h2]
          | succ m ihm =>
            intro a b c h1 h2
            simp only [zmultiStep] at h1 ⊢
            cases hs : zstep P a with
            | none => simp [hs] at h1
            | some a₁ =>
              simp only [hs, Option.bind_some] at h1 ⊢
              exact ihm a₁ b c h1 h2
        exact hcomp k z0 zk zk' hzk hstep'
    intro hH
    rw [Machine.isHalting_iff_exists_haltsAt] at hH
    obtain ⟨n, hn⟩ := hH
    obtain ⟨zn, hzn, _⟩ := hforever (n + 1)
    have hle : n + 1 ≤ t0 + (n + 1) := by omega
    have hnone := Machine.multiStep_eq_none_mono hn hle
    rw [multiStep_add, ← ZCfg.toCfg_init, zmultiStep_sound hM t0 hz0, Option.bind_some,
      zmultiStep_sound hM (n + 1) hzn] at hnone
    cases hnone

/-! ### Proof-tree certificate and universal soundness theorem -/

private inductive ProofTree where
  | halt5 (st : Fin 3) (c : Bool) (k : ℕ)
  | cycler (s p : ℕ)
  | tcyclerR (s p dL : ℕ)
  | tcyclerL (s p dR : ℕ)
  | ctl (iL iR : Fin 13) (t0 : ℕ) (inv : CTLInv)
  | branch (st : Fin 3) (c : Bool) (k : ℕ)
      (c00 c01 c02 c03 c04 c05 c10 c11 c12 c13 c14 c15 : ProofTree)

private def checkTree (P : PTM) : ProofTree → Bool
  | .halt5 st c k =>
    (k ≤ 20) && P.allOtherSome st c && (P.get st c).isNone &&
    match zmultiStep P ZCfg.init k with
    | some z => (z.st == st) && (z.c == c)
    | none => false
  | .cycler s p =>
    (0 < p) &&
    match zmultiStep P ZCfg.init s with
    | none => false
    | some z =>
      match zmultiStep P z p with
      | none => false
      | some z' => (z'.st == z.st) && (z'.c == z.c) && (trim z'.L == trim z.L) && (trim z'.R == trim z.R)
  | .tcyclerR s p dL =>
    (0 < p) &&
    match zmultiStep P ZCfg.init s with
    | none => false
    | some z =>
      let Lpre := padPrefix z.L dL
      match zmultiStepNoL P ⟨z.st, Lpre, z.c, z.R⟩ p with
      | none => false
      | some z' => (z'.st == z.st) && (z'.c == z.c) && (trim z'.R == trim z.R) && (Lpre == z'.L.take dL)
  | .tcyclerL s p dR =>
    (0 < p) &&
    match zmultiStep P ZCfg.init s with
    | none => false
    | some z =>
      let Rpre := padPrefix z.R dR
      match zmultiStepNoR P ⟨z.st, z.L, z.c, Rpre⟩ p with
      | none => false
      | some z' => (z'.st == z.st) && (z'.c == z.c) && (trim z'.L == trim z.L) && (Rpre == z'.R.take dR)
  | .ctl iL iR t0 inv =>
    checkCTL P iL iR t0 inv
  | .branch st c k c00 c01 c02 c03 c04 c05 c10 c11 c12 c13 c14 c15 =>
    (k ≤ 20) && (P.get st c).isNone &&
    (match zmultiStep P ZCfg.init k with
     | some z => (z.st == st) && (z.c == c)
     | none => false) &&
    checkTree (P.set st c ⟨false, .left,  0⟩) c00 &&
    checkTree (P.set st c ⟨false, .left,  1⟩) c01 &&
    checkTree (P.set st c ⟨false, .left,  2⟩) c02 &&
    checkTree (P.set st c ⟨false, .right, 0⟩) c03 &&
    checkTree (P.set st c ⟨false, .right, 1⟩) c04 &&
    checkTree (P.set st c ⟨false, .right, 2⟩) c05 &&
    checkTree (P.set st c ⟨true,  .left,  0⟩) c10 &&
    checkTree (P.set st c ⟨true,  .left,  1⟩) c11 &&
    checkTree (P.set st c ⟨true,  .left,  2⟩) c12 &&
    checkTree (P.set st c ⟨true,  .right, 0⟩) c13 &&
    checkTree (P.set st c ⟨true,  .right, 1⟩) c14 &&
    checkTree (P.set st c ⟨true,  .right, 2⟩) c15

private lemma halts_at_undef {P : PTM} {M : Machine Bool (Fin 3)}
    (hM : P.Matches M) {k : ℕ} {z : ZCfg}
    (hz : zmultiStep P ZCfg.init k = some z)
    (hk : k ≤ 20) :
    (M z.st z.c = none → ∃ m ≤ 21, M.HaltsAfter (Machine.init []) m) ∧
    (∀ s, M z.st z.c = some (none, s) → ∃ m ≤ 21, M.HaltsAfter (Machine.init []) m) := by
  have hmk : M.multiStep (Machine.init []) k = some z.toCfg := by
    rw [← ZCfg.toCfg_init]; exact zmultiStep_sound hM k hz
  constructor
  · intro hnone
    refine ⟨k, by omega, ?_⟩
    rw [Machine.HaltsAfter, Machine.multiStep_succ, hmk, Option.bind_some]
    simp [ZCfg.toCfg, Machine.step, hnone]
  · intro ⟨w, d⟩ hsome
    refine ⟨k + 1, by omega, ?_⟩
    rw [Machine.HaltsAfter, Machine.multiStep_succ, Machine.multiStep_succ, hmk, Option.bind_some]
    simp [ZCfg.toCfg, Machine.step, hsome]

private theorem checkTree_sound (T : ProofTree) :
    ∀ (P : PTM) (M : Machine Bool (Fin 3)),
      P.Matches M → checkTree P T = true →
      M.IsHalting → ∃ k ≤ 21, M.HaltsAfter (Machine.init []) k := by
  induction T with
  | halt5 st c k =>
    intro P M hM hok hH
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hk, h5⟩, _⟩, hsim⟩
    cases hz : zmultiStep P ZCfg.init k with
    | none => simp [hz] at hsim
    | some z =>
      rw [hz] at hsim
      simp only [Bool.and_eq_true, beq_iff_eq] at hsim
      rcases hsim with ⟨rfl, rfl⟩
      have hundef := halts_at_undef hM hz hk
      cases hcur : M z.st z.c with
      | none => exact hundef.1 hcur
      | some v =>
        rcases v with ⟨q', s⟩
        cases q' with
        | none => exact hundef.2 s hcur
        | some ns => exact absurd hH (P.allOtherSome_not_halting hM z.st z.c h5 ns s hcur)
  | cycler s p =>
    intro P M hM hok hH
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨hp, hsim⟩
    cases hz : zmultiStep P ZCfg.init s with
    | none => simp [hz] at hsim
    | some z =>
      rw [hz] at hsim; dsimp only at hsim
      cases hz' : zmultiStep P z p with
      | none => simp [hz'] at hsim
      | some z' =>
        rw [hz'] at hsim; dsimp only at hsim
        simp only [Bool.and_eq_true, beq_iff_eq] at hsim
        rcases hsim with ⟨⟨⟨hst, hc⟩, hL⟩, hR⟩
        have hcfg : z'.toCfg = z.toCfg := toCfg_eq_of_trim hst hc hL hR
        have hs' : M.multiStep (Machine.init []) s = some z.toCfg := by
          rw [← ZCfg.toCfg_init]; exact zmultiStep_sound hM s hz
        have hp' : M.multiStep z.toCfg p = some z.toCfg := by
          have htmp := zmultiStep_sound hM p hz'; rwa [hcfg] at htmp
        exact absurd hH (not_isHalting_of_cycle hp hs' hp')
  | tcyclerR s p dL =>
    intro P M hM hok hH
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨hp, hsim⟩
    cases hz : zmultiStep P ZCfg.init s with
    | none => simp [hz] at hsim
    | some z =>
      rw [hz] at hsim; dsimp only at hsim
      set Lpre := padPrefix z.L dL
      cases hz' : zmultiStepNoL P ⟨z.st, Lpre, z.c, z.R⟩ p with
      | none => rw [hz'] at hsim; cases hsim
      | some z' =>
        rw [hz'] at hsim; dsimp only at hsim
        simp only [Bool.and_eq_true, beq_iff_eq] at hsim
        rcases hsim with ⟨⟨⟨hst, hc⟩, hR⟩, hpre⟩
        have hLsplit : z'.L = Lpre ++ z'.L.drop dL := by
          rw [hpre, List.take_append_drop]
        have hstep_ext : ∀ Lext : List Bool,
            M.multiStep (ZCfg.mk z.st (Lpre ++ Lext) z.c z.R).toCfg p =
              some (ZCfg.mk z.st (Lpre ++ (z'.L.drop dL ++ Lext)) z.c z.R).toCfg := by
          intro Lext
          have h1 := zmultiStepNoL_append p (show zmultiStepNoL P ⟨z.st, Lpre, z.c, z.R⟩ p =
            some ⟨z'.st, z'.L, z'.c, z'.R⟩ from hz') Lext
          have h2 := zmultiStep_sound hM p h1
          rw [h2]
          congr 1
          apply Cfg.ext
          · simp [ZCfg.toCfg, hst]
          · simp only [ZCfg.toCfg, hc]
            congr 1
            · congr 1; rw [← List.append_assoc, ← hLsplit]
            · rw [← listBlank_mk_trim z'.R, ← listBlank_mk_trim z.R, hR]
        have hloop : ∀ k : ℕ, ∃ Lext : List Bool,
            M.multiStep (ZCfg.mk z.st (Lpre ++ z.L.drop dL) z.c z.R).toCfg (k * p) =
              some (ZCfg.mk z.st (Lpre ++ Lext) z.c z.R).toCfg := by
          intro k
          induction k with
          | zero => exact ⟨z.L.drop dL, by simp⟩
          | succ k ih =>
            obtain ⟨Lext, hk⟩ := ih
            refine ⟨z'.L.drop dL ++ Lext, ?_⟩
            rw [Nat.succ_mul, multiStep_add, hk, Option.bind_some, hstep_ext Lext]
        have hinit_eq : (ZCfg.mk z.st (Lpre ++ z.L.drop dL) z.c z.R).toCfg = z.toCfg := by
          apply Cfg.ext
          · rfl
          · simp only [ZCfg.toCfg]
            congr 1
            exact listBlank_mk_padPrefix_append z.L dL
        rw [Machine.isHalting_iff_exists_haltsAt] at hH
        obtain ⟨n, hn⟩ := hH
        have hle : n + 1 ≤ s + (n + 1) * p := by
          have : n + 1 ≤ (n + 1) * p := Nat.le_mul_of_pos_right _ hp
          omega
        have hnone := Machine.multiStep_eq_none_mono hn hle
        obtain ⟨Lext, hLext⟩ := hloop (n + 1)
        rw [multiStep_add, ← ZCfg.toCfg_init, zmultiStep_sound hM s hz, Option.bind_some,
          ← hinit_eq, hLext] at hnone
        cases hnone
  | tcyclerL s p dR =>
    intro P M hM hok hH
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨hp, hsim⟩
    cases hz : zmultiStep P ZCfg.init s with
    | none => simp [hz] at hsim
    | some z =>
      rw [hz] at hsim; dsimp only at hsim
      set Rpre := padPrefix z.R dR
      cases hz' : zmultiStepNoR P ⟨z.st, z.L, z.c, Rpre⟩ p with
      | none => rw [hz'] at hsim; cases hsim
      | some z' =>
        rw [hz'] at hsim; dsimp only at hsim
        simp only [Bool.and_eq_true, beq_iff_eq] at hsim
        rcases hsim with ⟨⟨⟨hst, hc⟩, hL⟩, hpre⟩
        have hRsplit : z'.R = Rpre ++ z'.R.drop dR := by
          rw [hpre, List.take_append_drop]
        have hstep_ext : ∀ Rext : List Bool,
            M.multiStep (ZCfg.mk z.st z.L z.c (Rpre ++ Rext)).toCfg p =
              some (ZCfg.mk z.st z.L z.c (Rpre ++ (z'.R.drop dR ++ Rext))).toCfg := by
          intro Rext
          have h1 := zmultiStepNoR_append p (show zmultiStepNoR P ⟨z.st, z.L, z.c, Rpre⟩ p =
            some ⟨z'.st, z'.L, z'.c, z'.R⟩ from hz') Rext
          have h2 := zmultiStep_sound hM p h1
          rw [h2]
          congr 1
          apply Cfg.ext
          · simp [ZCfg.toCfg, hst]
          · simp only [ZCfg.toCfg, hc]
            congr 1
            · rw [← listBlank_mk_trim z'.L, ← listBlank_mk_trim z.L, hL]
            · congr 1; rw [← List.append_assoc, ← hRsplit]
        have hloop : ∀ k : ℕ, ∃ Rext : List Bool,
            M.multiStep (ZCfg.mk z.st z.L z.c (Rpre ++ z.R.drop dR)).toCfg (k * p) =
              some (ZCfg.mk z.st z.L z.c (Rpre ++ Rext)).toCfg := by
          intro k
          induction k with
          | zero => exact ⟨z.R.drop dR, by simp⟩
          | succ k ih =>
            obtain ⟨Rext, hk⟩ := ih
            refine ⟨z'.R.drop dR ++ Rext, ?_⟩
            rw [Nat.succ_mul, multiStep_add, hk, Option.bind_some, hstep_ext Rext]
        have hinit_eq : (ZCfg.mk z.st z.L z.c (Rpre ++ z.R.drop dR)).toCfg = z.toCfg := by
          apply Cfg.ext
          · rfl
          · simp only [ZCfg.toCfg]
            congr 1
            exact listBlank_mk_padPrefix_append z.R dR
        rw [Machine.isHalting_iff_exists_haltsAt] at hH
        obtain ⟨n, hn⟩ := hH
        have hle : n + 1 ≤ s + (n + 1) * p := by
          have : n + 1 ≤ (n + 1) * p := Nat.le_mul_of_pos_right _ hp
          omega
        have hnone := Machine.multiStep_eq_none_mono hn hle
        obtain ⟨Rext, hRext⟩ := hloop (n + 1)
        rw [multiStep_add, ← ZCfg.toCfg_init, zmultiStep_sound hM s hz, Option.bind_some,
          ← hinit_eq, hRext] at hnone
        cases hnone
  | ctl iL iR t0 inv =>
    intro P M hM hok hH
    exact absurd hH (checkCTL_sound hM hok)
  | branch st c k c00 c01 c02 c03 c04 c05 c10 c11 c12 c13 c14 c15
      ih00 ih01 ih02 ih03 ih04 ih05 ih10 ih11 ih12 ih13 ih14 ih15 =>
    intro P M hM hok hH
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, _⟩, hsim⟩, h00⟩, h01⟩, h02⟩, h03⟩, h04⟩, h05⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    cases hz : zmultiStep P ZCfg.init k with
    | none => simp [hz] at hsim
    | some z =>
      rw [hz] at hsim
      simp only [Bool.and_eq_true, beq_iff_eq] at hsim
      rcases hsim with ⟨rfl, rfl⟩
      have hundef := halts_at_undef hM hz hk
      cases hcur : M z.st z.c with
      | none => exact hundef.1 hcur
      | some v =>
        rcases v with ⟨q', ⟨w, d⟩⟩
        cases q' with
        | none => exact hundef.2 ⟨w, d⟩ hcur
        | some ns =>
          cases w <;> cases d <;> fin_cases ns
          · exact ih00 _ M (P.matches_set hM _ _ _ hcur) h00 hH
          · exact ih01 _ M (P.matches_set hM _ _ _ hcur) h01 hH
          · exact ih02 _ M (P.matches_set hM _ _ _ hcur) h02 hH
          · exact ih03 _ M (P.matches_set hM _ _ _ hcur) h03 hH
          · exact ih04 _ M (P.matches_set hM _ _ _ hcur) h04 hH
          · exact ih05 _ M (P.matches_set hM _ _ _ hcur) h05 hH
          · exact ih10 _ M (P.matches_set hM _ _ _ hcur) h10 hH
          · exact ih11 _ M (P.matches_set hM _ _ _ hcur) h11 hH
          · exact ih12 _ M (P.matches_set hM _ _ _ hcur) h12 hH
          · exact ih13 _ M (P.matches_set hM _ _ _ hcur) h13 hH
          · exact ih14 _ M (P.matches_set hM _ _ _ hcur) h14 hH
          · exact ih15 _ M (P.matches_set hM _ _ _ hcur) h15 hH

/-! ### Lower bound: Lin–Radó 3-state, 2-symbol champion (21 steps) -/

private def bb3Champ : Machine Bool (Fin 3)
  | ⟨0, _⟩, false => some (some 1, Stmt.write true .right)
  | ⟨0, _⟩, true  => some (none,   Stmt.write true .right)
  | ⟨1, _⟩, false => some (some 1, Stmt.write true .left)
  | ⟨1, _⟩, true  => some (some 2, Stmt.write false .right)
  | ⟨2, _⟩, false => some (some 2, Stmt.write true .left)
  | ⟨2, _⟩, true  => some (some 0, Stmt.write true .left)

private def bb3ChampPTM : PTM where
  t00 := some ⟨true,  .right, 1⟩
  t01 := none
  t10 := some ⟨true,  .left,  1⟩
  t11 := some ⟨false, .right, 2⟩
  t20 := some ⟨true,  .left,  2⟩
  t21 := some ⟨true,  .left,  0⟩

private lemma bb3Champ_matches : bb3ChampPTM.Matches bb3Champ := by
  intro st c a h
  fin_cases st <;> cases c <;> simp [bb3ChampPTM, PTM.get] at h <;> subst h <;> rfl

private lemma bb3Champ_step20 :
    ∃ z : ZCfg, zmultiStep bb3ChampPTM ZCfg.init 20 = some z ∧ z.st = 0 ∧ z.c = true := by
  have h : (match zmultiStep bb3ChampPTM ZCfg.init 20 with
      | some z => z.st == 0 && z.c == true
      | none => false) = true := by decide
  cases hz : zmultiStep bb3ChampPTM ZCfg.init 20 with
  | none => rw [hz] at h; cases h
  | some z =>
    rw [hz] at h; dsimp only at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨z, rfl, h.1, h.2⟩

private lemma bb3Champ_haltingNumber : bb3Champ.haltingNumber = (21 : ENat) := by
  obtain ⟨z, hz, hst, hc⟩ := bb3Champ_step20
  have h20 : bb3Champ.multiStep (Machine.init []) 20 = some z.toCfg := by
    rw [← ZCfg.toCfg_init]; exact zmultiStep_sound bb3Champ_matches 20 hz
  have h21 : bb3Champ.multiStep (Machine.init []) 21 =
      some ⟨none, (z.toCfg.tape.write true).move .right⟩ := by
    rw [Machine.multiStep_succ, h20, Option.bind_some]
    simp [ZCfg.toCfg, Machine.step, hst, hc, bb3Champ]
  have h22 : bb3Champ.multiStep (Machine.init []) 22 = none := by
    rw [Machine.multiStep_succ, h21, Option.bind_some]
    rfl
  exact Machine.haltingNumber_def bb3Champ 21 ⟨_, h21⟩ h22

private lemma bb3Champ_isHalting : bb3Champ.IsHalting := by
  rw [Machine.isHalting_iff_exists_haltsAt]
  obtain ⟨z, hz, hst, hc⟩ := bb3Champ_step20
  have h20 : bb3Champ.multiStep (Machine.init []) 20 = some z.toCfg := by
    rw [← ZCfg.toCfg_init]; exact zmultiStep_sound bb3Champ_matches 20 hz
  refine ⟨21, ?_⟩
  rw [Machine.HaltsAfter, Machine.multiStep_succ, Machine.multiStep_succ, h20, Option.bind_some]
  simp [ZCfg.toCfg, Machine.step, hst, hc, bb3Champ]

private lemma bb3_lower_bound : (21 : ℕ) ∈ { N : ℕ | ∃ C : Candidate 3, C.M.haltingNumber = N } := by
  refine ⟨{
    Γ := Bool
    Λ := Fin 3
    Γ_fintype := inferInstance
    Γ_card := by decide
    Γ_inhabited := inferInstance
    Λ_fintype := inferInstance
    Λ_card := by decide
    Λ_inhabited := inferInstance
    M := bb3Champ
    M_isHalting := bb3Champ_isHalting
  }, bb3Champ_haltingNumber⟩


/-! ### Verified 24-subtree Tree Normal Form certificate for BB(3) = 21 -/

private abbrev F : Bool := false
private abbrev T : Bool := true
private def z6 : V6 Bool := ⟨F, F, F, F, F, F⟩
private def z26 : V2 (V6 Bool) := ⟨z6, z6⟩
private def z626 : V6 (V2 (V6 Bool)) := ⟨z26, z26, z26, z26, z26, z26⟩

private def inv_0 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩⟩,⟨⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26⟩,⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩⟩⟩
private def inv_1 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26⟩,⟨⟨⟨T,F,F,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,⟨⟨T,F,F,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26⟩,⟨⟨⟨T,F,T,F,F,F⟩,z6⟩,⟨⟨T,F,T,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩⟩
private def inv_2 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨z6,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_3 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩⟩⟩
private def inv_4 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_5 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩⟩,⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩⟩
private def inv_6 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,z626⟩
private def inv_7 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨z6,⟨T,T,F,F,F,F⟩⟩,⟨z6,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_8 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩,⟨z6,⟨F,T,F,F,F,F⟩⟩,⟨z6,⟨F,F,T,F,F,F⟩⟩,z26,z26,z26⟩,⟨⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26⟩,⟨z26,⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩⟩
private def inv_9 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩⟩
private def inv_10 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_11 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26⟩,⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩⟩⟩
private def inv_12 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩⟩,⟨⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩⟩
private def inv_13 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩⟩
private def inv_14 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩⟩,⟨⟨⟨T,F,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,F,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩⟩
private def inv_15 : CTLInv := ⟨⟨⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,⟨z6,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26⟩,⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_16 : CTLInv := ⟨⟨⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩⟩,⟨⟨⟨T,T,T,T,T,T⟩,z6⟩,⟨⟨T,T,T,T,T,T⟩,z6⟩,z26,z26,z26,z26⟩,⟨⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩⟩
private def inv_17 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_18 : CTLInv := ⟨⟨⟨⟨T,F,T,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨z6,⟨F,F,T,F,F,F⟩⟩,⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26⟩,⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26⟩,⟨z26,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_19 : CTLInv := ⟨⟨⟨⟨T,F,T,F,F,F⟩,⟨F,T,T,F,F,F⟩⟩,⟨z6,⟨F,T,T,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨T,T,T,T,T,T⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_20 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26⟩,⟨⟨⟨T,F,F,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,⟨⟨T,F,F,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26⟩,⟨⟨⟨F,F,T,F,F,F⟩,z6⟩,⟨⟨T,F,T,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩⟩
private def inv_21 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨⟨T,F,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,F,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩⟩
private def inv_22 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩⟩⟩
private def inv_23 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_24 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩⟩
private def inv_25 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨z6,⟨T,T,F,F,F,F⟩⟩,⟨z6,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_26 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,z626⟩
private def inv_27 : CTLInv := ⟨⟨⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26⟩,⟨z26,⟨⟨T,F,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨z6,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,z6⟩,⟨⟨F,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩⟩
private def inv_28 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨z6,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_29 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26⟩,⟨⟨z6,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26⟩⟩
private def inv_30 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨z6,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26⟩,⟨z26,⟨⟨T,F,F,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨⟨z6,⟨T,F,T,F,F,F⟩⟩,z26,⟨z6,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26⟩⟩
private def inv_31 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨z6,⟨T,T,F,F,F,F⟩⟩,⟨z6,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_32 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,⟨z6,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26⟩⟩
private def inv_33 : CTLInv := ⟨⟨⟨⟨T,T,T,T,T,T⟩,z6⟩,⟨⟨T,T,T,T,T,T⟩,z6⟩,z26,z26,z26,z26⟩,⟨⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩⟩⟩
private def inv_34 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩⟩⟩
private def inv_35 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,F,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩⟩⟩
private def inv_36 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨z6,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_37 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,⟨⟨T,F,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩⟩⟩
private def inv_38 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩⟩⟩
private def inv_39 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨⟨F,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26⟩⟩
private def inv_40 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨⟨F,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_41 : CTLInv := ⟨⟨⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,z6⟩,z26,z26,z26,z26⟩,⟨⟨⟨T,T,T,T,T,T⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩⟩
private def inv_42 : CTLInv := ⟨⟨⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,z6⟩,z26,z26,z26,z26⟩,⟨⟨z6,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩⟩
private def inv_43 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,F,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,F,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26⟩,⟨⟨z6,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26⟩⟩
private def inv_44 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨z6,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩⟩
private def inv_45 : CTLInv := ⟨⟨⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩⟩,z626⟩
private def inv_46 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩⟩,⟨⟨⟨F,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩⟩
private def inv_47 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩⟩
private def inv_48 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨⟨z6,⟨T,T,F,F,F,F⟩⟩,⟨z6,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_49 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨z6,⟨T,T,F,F,F,F⟩⟩,⟨z6,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_50 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,z626⟩
private def inv_51 : CTLInv := ⟨⟨⟨⟨T,F,T,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨z6,⟨F,F,T,F,F,F⟩⟩,⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26⟩,⟨z26,⟨⟨T,F,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨z26,z26,⟨z6,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26⟩⟩
private def inv_52 : CTLInv := ⟨⟨⟨⟨T,T,F,T,F,F⟩,z6⟩,⟨z6,⟨T,T,F,T,F,F⟩⟩,⟨⟨T,T,F,T,F,F⟩,z6⟩,z26,z26,z26⟩,⟨⟨z6,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,F,F,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26⟩,⟨⟨z6,⟨T,F,T,F,F,F⟩⟩,z26,⟨z6,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26⟩⟩
private def inv_53 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨z6,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_54 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨z6,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_55 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,⟨⟨T,F,F,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26⟩,⟨⟨⟨F,F,T,F,F,F⟩,z6⟩,⟨⟨T,F,T,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26⟩⟩
private def inv_56 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩⟩
private def inv_57 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩,⟨⟨F,F,T,F,F,F⟩,⟨F,F,T,F,F,F⟩⟩⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩⟩
private def inv_58 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26⟩,⟨z26,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,F,T,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨z6,⟨F,F,T,F,F,F⟩⟩,⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26⟩⟩
private def inv_59 : CTLInv := ⟨⟨⟨⟨T,T,T,T,T,T⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,F,T,F,F,F⟩,⟨F,T,T,F,F,F⟩⟩,⟨z6,⟨F,T,T,F,F,F⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_60 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨F,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩⟩
private def inv_61 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,z6⟩,⟨⟨F,T,F,F,F,F⟩,z6⟩,z26,z26,z26⟩⟩
private def inv_62 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26⟩,⟨⟨z6,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,z6⟩,⟨⟨F,T,F,F,F,F⟩,z6⟩,z26,z26,z26⟩⟩
private def inv_63 : CTLInv := ⟨⟨⟨⟨T,F,T,F,F,F⟩,z6⟩,⟨z6,⟨F,F,T,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨⟨z6,⟨F,F,F,F,T,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨z6,⟨T,F,T,F,T,F⟩⟩,z26,z26,z26⟩,⟨⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26⟩⟩
private def inv_64 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨z6,⟨F,T,F,F,F,F⟩⟩,⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_65 : CTLInv := ⟨⟨⟨⟨T,F,T,F,F,F⟩,z6⟩,⟨z6,⟨F,F,T,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,F,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨z6,⟨T,F,T,F,F,F⟩⟩,z26,z26,z26⟩,⟨⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26⟩⟩
private def inv_66 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,F,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩⟩
private def inv_67 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_68 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,⟨⟨T,F,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩⟩
private def inv_69 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩⟩
private def inv_70 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨z6,⟨F,T,F,F,F,F⟩⟩,⟨z6,⟨F,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_71 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩,⟨⟨z6,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩⟩
private def inv_72 : CTLInv := ⟨⟨⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩,⟨⟨T,F,T,F,F,F⟩,⟨T,F,T,F,F,F⟩⟩⟩,⟨⟨⟨T,T,T,T,T,T⟩,z6⟩,⟨⟨T,T,T,T,T,T⟩,z6⟩,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩⟩
private def inv_73 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩⟩,⟨z26,⟨⟨T,F,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩⟩
private def inv_74 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩⟩
private def inv_75 : CTLInv := ⟨⟨⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨z26,⟨⟨T,F,F,F,F,F⟩,⟨T,T,F,F,F,F⟩⟩,z26,z26,z26,z26⟩,⟨z26,⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26⟩⟩
private def inv_76 : CTLInv := ⟨⟨⟨⟨T,F,F,F,F,F⟩,z6⟩,z26,z26,z26,z26,z26⟩,⟨⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨T,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩,⟨⟨F,T,F,F,F,F⟩,⟨F,T,F,F,F,F⟩⟩⟩,⟨z26,⟨⟨T,T,T,T,T,T⟩,⟨T,T,T,T,T,T⟩⟩,z26,z26,z26,z26⟩⟩

private def initPTM2 (w0 : Bool) (a1 : Act) : PTM where
  t00 := some ⟨w0, .right, 1⟩
  t01 := none
  t10 := some a1
  t11 := none
  t20 := none
  t21 := none

private def cert_0_0 : ProofTree := (.cycler 0 2)
private lemma cert_ok_0_0 : checkTree (initPTM2 false ⟨false, .left, 0⟩) cert_0_0 = true := by rfl
private def cert_0_1 : ProofTree := (.tcyclerL 1 1 0)
private lemma cert_ok_0_1 : checkTree (initPTM2 false ⟨false, .left, 1⟩) cert_0_1 = true := by rfl
private def cert_0_2 : ProofTree := (.branch 2 F 2 (.tcyclerL 0 3 1) (.tcyclerL 1 2 0) (.tcyclerL 2 1 0) (.tcyclerR 0 3 0) (.cycler 1 2) (.tcyclerR 2 1 0) (.branch 1 T 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.tcyclerL 2 3 0) (.tcyclerR 0 5 1) (.cycler 1 4) (.tcyclerR 2 3 1) (.cycler 3 2) (.tcyclerL 1 4 0) (.tcyclerL 2 3 0) (.branch 0 T 8 (.ctl 2 0 0 inv_0) (.tcyclerL 1 8 1) (.ctl 4 4 0 inv_1) (.tcyclerR 0 10 1) (.tcyclerR 4 5 0) (.halt5 2 T 9) (.cycler 8 4) (.cycler 14 2) (.halt5 2 T 13) (.tcyclerR 5 5 1) (.tcyclerR 4 5 0) (.halt5 2 T 9)) (.branch 2 T 6 (.tcyclerL 0 7 1) (.tcyclerL 1 6 0) (.tcyclerL 2 5 1) (.tcyclerR 0 7 1) (.cycler 1 6) (.tcyclerR 2 5 1) (.cycler 3 4) (.tcyclerL 1 6 0) (.ctl 1 0 0 inv_2) (.halt5 0 T 10) (.cycler 5 2) (.halt5 0 T 8)) (.branch 0 T 6 (.tcyclerL 0 7 1) (.tcyclerL 1 6 0) (.tcyclerL 2 5 1) (.tcyclerR 0 8 1) (.tcyclerR 4 3 0) (.halt5 2 T 7) (.halt5 2 T 9) (.tcyclerL 1 6 0) (.halt5 2 T 10) (.tcyclerR 5 5 1) (.tcyclerR 4 3 0) (.halt5 2 T 7))) (.tcyclerL 1 2 0) (.tcyclerL 2 1 0) (.tcyclerR 0 3 0) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.tcyclerL 2 3 1) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerR 2 3 0) (.branch 1 T 6 (.tcyclerL 0 7 1) (.tcyclerL 1 6 0) (.tcyclerL 2 5 1) (.tcyclerR 0 7 1) (.cycler 1 6) (.tcyclerR 2 5 1) (.cycler 5 2) (.tcyclerL 1 6 0) (.tcyclerL 4 5 0) (.halt5 0 T 12) (.cycler 3 4) (.halt5 0 T 10)) (.tcyclerL 1 4 0) (.branch 1 T 6 (.halt5 0 T 7) (.tcyclerL 1 7 0) (.tcyclerL 4 3 0) (.tcyclerR 0 7 1) (.ctl 0 0 0 inv_3) (.tcyclerR 2 5 1) (.halt5 0 T 7) (.tcyclerL 1 7 0) (.tcyclerL 4 3 0) (.halt5 0 T 16) (.ctl 0 0 0 inv_3) (.tcyclerL 9 5 0)) (.tcyclerR 0 5 0) (.cycler 3 2) (.tcyclerR 2 3 0)) (.tcyclerR 2 1 0))
private lemma cert_ok_0_2 : checkTree (initPTM2 false ⟨false, .left, 2⟩) cert_0_2 = true := by rfl
private def cert_0_3 : ProofTree := (.tcyclerR 0 2 0)
private lemma cert_ok_0_3 : checkTree (initPTM2 false ⟨false, .right, 0⟩) cert_0_3 = true := by rfl
private def cert_0_4 : ProofTree := (.tcyclerR 1 1 0)
private lemma cert_ok_0_4 : checkTree (initPTM2 false ⟨false, .right, 1⟩) cert_0_4 = true := by rfl
private def cert_0_5 : ProofTree := (.branch 2 F 2 (.tcyclerR 0 3 0) (.cycler 1 2) (.tcyclerL 2 1 0) (.tcyclerR 0 3 0) (.tcyclerR 1 2 0) (.tcyclerR 2 1 0) (.branch 1 T 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 2 3 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1) (.cycler 3 2) (.branch 2 T 6 (.tcyclerR 0 7 0) (.cycler 1 6) (.tcyclerL 2 5 0) (.tcyclerR 0 7 0) (.tcyclerR 1 6 0) (.tcyclerR 2 5 1) (.cycler 3 4) (.cycler 5 2) (.tcyclerL 2 5 0) (.tcyclerR 0 7 0) (.tcyclerR 1 6 0) (.halt5 0 T 8)) (.tcyclerL 2 3 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.branch 0 T 6 (.halt5 2 T 9) (.halt5 2 T 11) (.tcyclerL 2 5 1) (.tcyclerR 0 8 0) (.tcyclerR 4 3 0) (.halt5 2 T 7) (.halt5 2 T 9) (.halt5 2 T 8) (.halt5 2 T 10) (.tcyclerR 0 8 0) (.tcyclerR 4 3 0) (.halt5 2 T 7))) (.branch 2 T 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 2 3 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1) (.branch 1 T 6 (.tcyclerR 0 7 0) (.cycler 1 6) (.tcyclerL 2 5 0) (.tcyclerR 0 7 0) (.tcyclerR 1 6 0) (.tcyclerR 2 5 1) (.cycler 5 2) (.cycler 3 4) (.tcyclerL 2 5 0) (.tcyclerR 0 7 0) (.tcyclerR 1 6 0) (.halt5 0 T 10)) (.cycler 3 2) (.tcyclerL 2 3 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.branch 1 T 6 (.tcyclerR 3 5 0) (.ctl 0 0 0 inv_4) (.tcyclerL 2 5 1) (.halt5 0 T 7) (.tcyclerR 1 7 0) (.tcyclerR 4 3 0) (.cycler 6 2) (.ctl 0 0 0 inv_4) (.tcyclerR 9 5 0) (.halt5 0 T 7) (.tcyclerR 1 7 0) (.tcyclerR 4 3 0))) (.tcyclerL 2 1 0) (.tcyclerR 0 3 0) (.tcyclerR 1 2 0) (.tcyclerR 2 1 0))
private lemma cert_ok_0_5 : checkTree (initPTM2 false ⟨false, .right, 2⟩) cert_0_5 = true := by rfl
private def cert_0_6 : ProofTree := (.branch 1 T 3 (.cycler 0 4) (.tcyclerL 1 3 0) (.branch 2 F 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerR 4 1 0) (.tcyclerL 2 3 1) (.tcyclerL 1 4 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.branch 0 T 6 (.tcyclerL 0 7 1) (.tcyclerL 1 6 0) (.tcyclerL 4 3 1) (.tcyclerR 0 8 0) (.cycler 3 4) (.halt5 2 T 7) (.tcyclerL 2 5 1) (.tcyclerL 1 6 0) (.halt5 2 T 9) (.tcyclerR 0 8 0) (.halt5 2 T 8) (.halt5 2 T 7)) (.tcyclerR 4 1 0)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.branch 2 F 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0) (.tcyclerR 2 3 0) (.branch 2 T 8 (.tcyclerR 0 9 0) (.cycler 1 8) (.tcyclerL 4 5 0) (.tcyclerR 0 9 0) (.tcyclerR 1 8 1) (.tcyclerR 4 5 2) (.tcyclerR 2 7 0) (.cycler 5 4) (.tcyclerL 4 5 0) (.tcyclerR 0 9 0) (.halt5 0 T 10) (.tcyclerR 7 3 0)) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.branch 0 T 6 (.halt5 2 T 11) (.ctl 0 4 0 inv_5) (.tcyclerL 4 3 1) (.tcyclerR 0 8 0) (.tcyclerR 3 4 0) (.halt5 2 T 7) (.halt5 2 T 9) (.halt5 2 T 10) (.halt5 2 T 9) (.tcyclerR 0 8 0) (.tcyclerR 3 4 0) (.halt5 2 T 7)) (.tcyclerR 4 1 0)) (.cycler 2 2) (.tcyclerL 1 3 0) (.branch 2 F 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.tcyclerL 4 1 0) (.branch 0 T 5 (.cycler 0 6) (.tcyclerL 1 5 0) (.tcyclerR 0 7 0) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.tcyclerR 0 7 0) (.cycler 2 4) (.tcyclerL 1 5 0) (.cycler 4 2) (.tcyclerR 0 6 0) (.halt5 2 T 9) (.tcyclerR 0 7 0)) (.cycler 3 2) (.branch 2 T 5 (.cycler 0 6) (.tcyclerL 1 5 0) (.tcyclerR 6 1 0) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.tcyclerR 6 1 0) (.cycler 2 4) (.tcyclerL 1 5 0) (.cycler 4 2) (.tcyclerR 0 6 0) (.halt5 0 T 7) (.tcyclerR 6 1 0)) (.tcyclerL 2 3 1) (.tcyclerL 1 4 0) (.tcyclerL 4 1 0) (.branch 0 T 5 (.tcyclerL 0 7 1) (.tcyclerL 3 3 0) (.halt5 2 T 6) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.tcyclerR 0 7 0) (.tcyclerL 2 5 1) (.tcyclerL 3 3 0) (.halt5 2 T 6) (.tcyclerR 0 6 0) (.halt5 2 T 9) (.tcyclerR 0 7 0)) (.branch 2 T 6 (.tcyclerL 0 7 1) (.tcyclerL 1 6 0) (.halt5 0 T 9) (.halt5 0 T 7) (.cycler 3 4) (.halt5 0 T 10) (.tcyclerL 2 5 1) (.tcyclerL 1 6 0) (.tcyclerL 4 3 1) (.halt5 0 T 7) (.cycler 5 2) (.halt5 0 T 10)) (.branch 2 T 5 (.halt5 0 T 6) (.tcyclerL 3 3 0) (.tcyclerR 7 1 0) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.tcyclerR 6 1 0) (.halt5 0 T 6) (.tcyclerL 3 3 0) (.tcyclerL 4 3 1) (.tcyclerR 0 6 0) (.halt5 0 T 7) (.tcyclerR 6 1 0))) (.tcyclerR 0 4 0) (.branch 0 T 5 (.ctl 0 0 0 inv_6) (.tcyclerL 1 5 1) (.branch 2 F 6 (.tcyclerL 0 7 2) (.tcyclerL 1 6 1) (.tcyclerL 6 1 0) (.tcyclerR 2 5 0) (.halt5 2 T 13) (.halt5 2 T 8) (.tcyclerL 2 5 2) (.halt5 2 T 13) (.tcyclerL 6 1 0) (.tcyclerR 2 5 0) (.tcyclerL 4 3 0) (.halt5 2 T 8)) (.tcyclerR 0 7 0) (.tcyclerR 3 3 0) (.branch 2 T 6 (.tcyclerR 0 7 0) (.cycler 1 6) (.halt5 2 F 7) (.tcyclerR 0 7 0) (.tcyclerR 1 6 1) (.halt5 2 F 7) (.tcyclerR 2 5 0) (.ctl 0 1 0 inv_7) (.halt5 2 F 7) (.tcyclerR 0 7 0) (.tcyclerR 4 3 1) (.halt5 2 F 7)) (.ctl 0 0 0 inv_6) (.tcyclerR 8 5 0) (.branch 2 F 6 (.halt5 2 T 15) (.tcyclerL 1 6 1) (.tcyclerL 6 1 0) (.cycler 5 2) (.halt5 2 T 11) (.halt5 2 T 7) (.halt5 2 T 13) (.halt5 2 T 15) (.tcyclerL 6 1 0) (.halt5 2 T 8) (.halt5 2 T 11) (.halt5 2 T 7)) (.tcyclerR 0 7 0) (.tcyclerR 3 3 0) (.branch 2 T 6 (.halt5 2 F 8) (.cycler 3 4) (.halt5 2 F 8) (.tcyclerR 0 7 0) (.tcyclerR 1 6 1) (.halt5 2 F 7) (.cycler 5 2) (.tcyclerR 3 5 0) (.halt5 2 F 8) (.tcyclerR 0 7 0) (.tcyclerR 4 3 1) (.halt5 2 F 7))) (.branch 2 F 4 (.branch 0 T 5 (.cycler 0 6) (.tcyclerL 1 5 1) (.tcyclerL 0 7 2) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.tcyclerR 0 7 0) (.cycler 2 4) (.halt5 2 T 9) (.halt5 2 T 11) (.tcyclerR 0 6 0) (.tcyclerR 3 5 0) (.cycler 4 2)) (.cycler 3 2) (.branch 2 T 5 (.cycler 0 6) (.tcyclerL 1 5 1) (.tcyclerL 6 1 0) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.tcyclerL 6 1 0) (.cycler 2 4) (.cycler 8 2) (.tcyclerL 6 1 0) (.tcyclerR 0 6 0) (.halt5 0 T 7) (.cycler 4 2)) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0) (.branch 0 T 5 (.halt5 2 T 10) (.tcyclerL 1 5 1) (.tcyclerL 2 5 2) (.tcyclerR 0 7 0) (.tcyclerR 3 3 0) (.halt5 2 T 6) (.halt5 2 T 8) (.halt5 2 T 9) (.halt5 2 T 9) (.tcyclerR 0 7 0) (.tcyclerR 3 3 0) (.halt5 2 T 6)) (.branch 2 T 6 (.halt5 0 T 7) (.cycler 3 4) (.tcyclerL 5 6 1) (.tcyclerR 0 7 0) (.tcyclerR 1 6 1) (.halt5 0 T 9) (.halt5 0 T 7) (.cycler 5 2) (.tcyclerL 5 6 1) (.tcyclerR 0 7 0) (.halt5 0 T 8) (.tcyclerR 4 3 1)) (.branch 2 T 5 (.halt5 0 T 11) (.tcyclerL 1 5 1) (.tcyclerL 6 1 0) (.halt5 0 T 6) (.tcyclerR 3 3 0) (.tcyclerL 7 1 0) (.halt5 0 T 9) (.cycler 8 2) (.tcyclerL 6 1 0) (.halt5 0 T 6) (.tcyclerR 3 3 0) (.tcyclerR 4 3 1)) (.tcyclerR 0 5 0) (.branch 0 T 6 (.ctl 9 11 0 inv_8) (.tcyclerR 3 6 0) (.halt5 2 T 7) (.tcyclerR 0 8 0) (.tcyclerR 3 4 0) (.halt5 2 T 7) (.halt5 2 T 10) (.halt5 2 T 8) (.halt5 2 T 7) (.tcyclerR 0 8 0) (.tcyclerR 3 4 0) (.halt5 2 T 7)) (.tcyclerR 4 1 0)))
private lemma cert_ok_0_6 : checkTree (initPTM2 false ⟨true, .left, 0⟩) cert_0_6 = true := by rfl
private def cert_0_7 : ProofTree := (.tcyclerL 1 1 0)
private lemma cert_ok_0_7 : checkTree (initPTM2 false ⟨true, .left, 1⟩) cert_0_7 = true := by rfl
private def cert_0_8 : ProofTree := (.branch 2 F 2 (.tcyclerL 0 3 1) (.tcyclerL 1 2 0) (.tcyclerL 2 1 0) (.branch 0 T 3 (.cycler 0 4) (.tcyclerL 1 3 0) (.tcyclerR 0 5 0) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.tcyclerR 0 5 0) (.branch 1 T 5 (.cycler 0 6) (.tcyclerL 1 5 0) (.tcyclerR 0 7 0) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.tcyclerR 0 7 0) (.cycler 4 2) (.tcyclerL 1 5 0) (.cycler 2 4) (.tcyclerR 0 6 0) (.halt5 2 T 7) (.tcyclerR 0 7 0)) (.tcyclerL 1 3 0) (.cycler 2 2) (.tcyclerR 0 4 0) (.branch 2 T 5 (.halt5 1 T 10) (.tcyclerL 1 5 1) (.halt5 1 T 8) (.tcyclerR 3 3 0) (.halt5 1 T 6) (.tcyclerR 0 8 0) (.halt5 1 T 7) (.halt5 1 T 9) (.halt5 1 T 8) (.tcyclerR 3 3 0) (.halt5 1 T 6) (.tcyclerR 0 8 0)) (.tcyclerR 0 5 0)) (.branch 1 T 3 (.cycler 0 4) (.tcyclerL 1 3 0) (.cycler 1 4) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.tcyclerR 1 4 1) (.cycler 3 2) (.tcyclerL 1 3 0) (.cycler 2 2) (.tcyclerR 0 4 0) (.branch 2 T 5 (.halt5 0 T 13) (.tcyclerL 1 5 1) (.ctl 0 0 0 inv_9) (.halt5 0 T 6) (.tcyclerR 3 3 0) (.tcyclerR 1 7 1) (.halt5 0 T 11) (.tcyclerR 8 5 0) (.ctl 0 0 0 inv_9) (.halt5 0 T 6) (.tcyclerR 3 3 0) (.tcyclerR 1 7 1)) (.tcyclerR 1 4 1)) (.branch 2 T 3 (.cycler 0 4) (.tcyclerL 1 3 0) (.tcyclerR 4 1 0) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.tcyclerR 4 1 0) (.branch 1 T 5 (.cycler 0 6) (.tcyclerL 1 5 0) (.tcyclerR 6 1 0) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.tcyclerR 6 1 0) (.cycler 4 2) (.tcyclerL 1 5 0) (.cycler 2 4) (.tcyclerR 0 6 0) (.halt5 0 T 13) (.tcyclerR 6 1 0)) (.tcyclerL 1 3 0) (.cycler 2 2) (.tcyclerR 0 4 0) (.branch 1 T 6 (.halt5 0 T 7) (.tcyclerL 1 7 1) (.cycler 3 4) (.tcyclerR 0 7 0) (.tcyclerR 1 6 1) (.tcyclerR 7 1 0) (.halt5 0 T 7) (.tcyclerL 5 5 1) (.cycler 5 2) (.tcyclerR 0 7 0) (.tcyclerR 4 3 1) (.tcyclerR 7 1 0)) (.tcyclerR 4 1 0)) (.branch 1 T 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.tcyclerL 2 3 0) (.branch 0 T 5 (.cycler 0 6) (.tcyclerL 1 5 0) (.tcyclerR 0 9 1) (.tcyclerR 0 6 1) (.tcyclerR 1 5 2) (.tcyclerR 0 9 1) (.tcyclerR 0 8 1) (.tcyclerL 1 5 0) (.cycler 2 4) (.tcyclerR 5 6 0) (.halt5 2 T 7) (.halt5 2 T 8)) (.tcyclerR 1 5 2) (.branch 2 T 5 (.cycler 0 6) (.tcyclerL 1 5 0) (.tcyclerR 6 3 1) (.tcyclerR 0 6 1) (.tcyclerR 1 5 2) (.tcyclerR 6 3 1) (.tcyclerR 6 3 0) (.tcyclerL 1 5 0) (.cycler 2 4) (.halt5 0 T 9) (.tcyclerR 8 3 0) (.halt5 0 T 7)) (.cycler 3 2) (.tcyclerL 1 4 0) (.tcyclerL 2 3 0) (.branch 0 T 5 (.tcyclerL 0 7 1) (.tcyclerL 1 10 1) (.halt5 2 T 6) (.tcyclerR 0 6 1) (.tcyclerR 4 5 0) (.halt5 2 T 13) (.cycler 3 4) (.cycler 4 2) (.halt5 2 T 6) (.tcyclerR 5 6 0) (.halt5 2 T 7) (.halt5 2 T 8)) (.branch 2 T 7 (.halt5 0 T 8) (.tcyclerL 1 10 1) (.tcyclerL 8 5 0) (.halt5 0 T 8) (.tcyclerR 5 3 0) (.tcyclerR 5 6 0) (.halt5 0 T 8) (.tcyclerR 4 5 0) (.ctl 1 0 0 inv_10) (.halt5 0 T 8) (.tcyclerR 5 3 0) (.halt5 0 T 10)) (.branch 2 T 5 (.halt5 0 T 6) (.halt5 0 T 8) (.halt5 0 T 11) (.tcyclerR 0 6 1) (.halt5 0 T 8) (.halt5 0 T 10) (.halt5 0 T 6) (.cycler 4 2) (.tcyclerL 2 5 1) (.halt5 0 T 9) (.halt5 0 T 10) (.halt5 0 T 7))) (.tcyclerL 1 2 0) (.tcyclerL 2 1 0) (.branch 0 T 3 (.tcyclerL 0 5 1) (.branch 1 T 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.halt5 2 T 11) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerR 0 6 0) (.cycler 4 2) (.tcyclerL 1 4 0) (.tcyclerL 2 3 1) (.tcyclerR 0 5 0) (.halt5 2 T 6) (.tcyclerR 0 6 0)) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.tcyclerL 4 7 1) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerR 0 6 0) (.halt5 1 T 6) (.tcyclerL 1 4 0) (.tcyclerL 2 3 1) (.tcyclerR 0 5 0) (.halt5 1 T 7) (.tcyclerR 0 6 0)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.tcyclerR 0 5 0) (.branch 1 T 6 (.tcyclerL 0 7 1) (.tcyclerL 1 6 0) (.ctl 2 0 0 inv_11) (.tcyclerR 0 10 1) (.tcyclerR 1 7 2) (.halt5 2 T 7) (.cycler 5 2) (.tcyclerL 1 6 0) (.tcyclerL 2 5 1) (.cycler 3 4) (.halt5 2 T 9) (.halt5 2 T 7)) (.branch 1 T 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.halt5 2 T 14) (.tcyclerL 1 5 0) (.tcyclerR 1 5 1) (.halt5 2 T 5) (.cycler 4 2) (.tcyclerL 1 4 0) (.tcyclerL 2 3 1) (.cycler 3 2) (.halt5 2 T 7) (.halt5 2 T 5)) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.halt5 1 T 7) (.cycler 2 4) (.halt5 1 T 5) (.tcyclerR 0 7 0) (.halt5 1 T 6) (.tcyclerL 1 4 0) (.tcyclerL 2 3 1) (.cycler 3 2) (.halt5 1 T 5) (.tcyclerR 0 7 0)) (.tcyclerR 0 4 0) (.branch 2 T 5 (.halt5 1 T 13) (.halt5 1 T 6) (.halt5 1 T 12) (.tcyclerR 3 3 0) (.halt5 1 T 6) (.tcyclerR 0 8 0) (.halt5 1 T 7) (.halt5 1 T 6) (.halt5 1 T 9) (.tcyclerR 3 3 0) (.halt5 1 T 6) (.tcyclerR 0 8 0)) (.tcyclerR 0 5 0)) (.branch 1 T 3 (.branch 0 T 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.halt5 2 T 7) (.tcyclerR 0 5 0) (.cycler 1 4) (.halt5 2 T 7) (.tcyclerL 0 7 1) (.tcyclerL 1 4 0) (.tcyclerL 2 3 1) (.tcyclerR 0 5 0) (.halt5 2 T 6) (.halt5 2 T 7)) (.tcyclerL 1 4 0) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.tcyclerL 4 3 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerR 4 4 0) (.tcyclerL 4 5 0) (.tcyclerL 1 4 0) (.tcyclerL 2 3 1) (.tcyclerR 0 5 0) (.cycler 3 4) (.tcyclerR 4 4 0)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.branch 2 T 6 (.tcyclerR 0 12 0) (.ctl 0 0 0 inv_12) (.tcyclerL 10 3 0) (.halt5 0 T 7) (.tcyclerR 3 4 0) (.tcyclerR 4 4 0) (.tcyclerR 3 8 0) (.tcyclerL 6 6 0) (.tcyclerR 2 8 0) (.halt5 0 T 7) (.tcyclerR 3 4 0) (.tcyclerR 4 4 0)) (.branch 0 T 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.halt5 2 T 7) (.tcyclerR 0 6 0) (.cycler 5 2) (.halt5 2 T 5) (.cycler 5 2) (.tcyclerL 1 4 0) (.tcyclerL 2 3 1) (.tcyclerR 0 6 0) (.cycler 3 2) (.halt5 2 T 5)) (.tcyclerL 1 4 0) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.tcyclerL 4 3 0) (.halt5 0 T 5) (.cycler 2 4) (.tcyclerR 4 4 0) (.tcyclerL 2 5 1) (.tcyclerL 1 4 0) (.tcyclerL 2 3 1) (.halt5 0 T 5) (.cycler 3 2) (.tcyclerR 4 4 0)) (.tcyclerR 0 4 0) (.branch 2 T 5 (.halt5 0 T 6) (.tcyclerL 1 8 1) (.tcyclerL 6 3 0) (.halt5 0 T 6) (.tcyclerR 3 3 0) (.tcyclerR 4 4 1) (.halt5 0 T 6) (.tcyclerR 3 5 1) (.ctl 0 0 0 inv_13) (.halt5 0 T 6) (.tcyclerR 3 3 0) (.tcyclerR 4 4 1)) (.branch 2 T 6 (.halt5 0 T 7) (.tcyclerR 2 6 0) (.tcyclerL 8 3 0) (.halt5 0 T 7) (.tcyclerR 3 4 0) (.tcyclerR 4 4 0) (.halt5 0 T 7) (.cycler 6 2) (.tcyclerL 6 5 0) (.halt5 0 T 7) (.tcyclerR 3 4 0) (.tcyclerR 4 4 0))) (.branch 2 T 3 (.branch 0 T 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.tcyclerR 5 1 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerR 5 1 0) (.halt5 1 T 6) (.tcyclerL 1 4 0) (.tcyclerL 2 3 1) (.tcyclerR 0 5 0) (.tcyclerL 0 7 1) (.tcyclerR 5 1 0)) (.branch 1 T 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.tcyclerR 5 1 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerR 5 1 0) (.cycler 4 2) (.tcyclerL 1 4 0) (.tcyclerL 2 3 1) (.tcyclerR 0 5 0) (.tcyclerL 1 6 0) (.tcyclerR 5 1 0)) (.tcyclerR 5 1 0) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.tcyclerR 4 1 0) (.branch 0 T 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.halt5 1 T 11) (.tcyclerR 0 6 0) (.halt5 1 T 5) (.halt5 1 T 7) (.halt5 1 T 6) (.tcyclerL 1 4 0) (.tcyclerL 2 3 1) (.tcyclerR 0 6 0) (.halt5 1 T 5) (.cycler 3 2)) (.branch 1 T 4 (.tcyclerL 0 5 1) (.tcyclerL 1 4 0) (.tcyclerL 1 9 0) (.halt5 0 T 5) (.tcyclerR 1 5 1) (.tcyclerL 1 5 0) (.cycler 4 2) (.tcyclerL 1 4 0) (.tcyclerL 2 3 1) (.halt5 0 T 5) (.tcyclerR 4 5 0) (.cycler 3 2)) (.tcyclerL 2 3 1) (.tcyclerR 0 4 0) (.branch 1 T 6 (.halt5 0 T 7) (.tcyclerL 1 8 1) (.cycler 3 4) (.tcyclerR 0 7 0) (.tcyclerR 1 6 1) (.tcyclerR 7 1 0) (.halt5 0 T 7) (.tcyclerL 5 6 1) (.cycler 5 2) (.tcyclerR 0 7 0) (.tcyclerR 4 3 1) (.tcyclerR 7 1 0)) (.tcyclerR 4 1 0)))
private lemma cert_ok_0_8 : checkTree (initPTM2 false ⟨true, .left, 2⟩) cert_0_8 = true := by rfl
private def cert_0_9 : ProofTree := (.tcyclerR 0 2 0)
private lemma cert_ok_0_9 : checkTree (initPTM2 false ⟨true, .right, 0⟩) cert_0_9 = true := by rfl
private def cert_0_10 : ProofTree := (.tcyclerR 1 1 0)
private lemma cert_ok_0_10 : checkTree (initPTM2 false ⟨true, .right, 1⟩) cert_0_10 = true := by rfl
private def cert_0_11 : ProofTree := (.branch 2 F 2 (.branch 0 T 3 (.cycler 0 4) (.tcyclerL 1 3 1) (.tcyclerL 0 5 2) (.tcyclerR 0 4 0) (.tcyclerR 1 3 0) (.tcyclerR 0 5 0) (.branch 1 T 5 (.cycler 0 6) (.tcyclerL 1 5 1) (.tcyclerL 0 7 2) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.tcyclerR 0 7 0) (.cycler 4 2) (.halt5 2 T 7) (.halt5 2 T 9) (.tcyclerR 0 6 0) (.ctl 0 1 0 inv_14) (.cycler 2 4)) (.branch 2 T 5 (.tcyclerL 3 3 0) (.halt5 1 T 6) (.tcyclerL 0 8 2) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.tcyclerR 0 7 0) (.tcyclerL 3 3 0) (.halt5 1 T 6) (.tcyclerL 4 5 1) (.tcyclerR 0 6 0) (.halt5 1 T 9) (.halt5 1 T 8)) (.branch 2 T 7 (.tcyclerL 3 5 0) (.halt5 1 T 8) (.tcyclerL 0 10 2) (.tcyclerR 0 8 1) (.ctl 4 4 0 inv_15) (.ctl 0 2 0 inv_16) (.tcyclerL 3 5 0) (.halt5 1 T 8) (.tcyclerL 4 5 1) (.cycler 13 2) (.halt5 1 T 12) (.cycler 7 4)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 0) (.cycler 2 2)) (.branch 1 T 3 (.cycler 0 4) (.tcyclerL 1 3 1) (.tcyclerL 1 4 1) (.tcyclerR 0 4 0) (.tcyclerR 1 3 0) (.cycler 1 4) (.cycler 3 2) (.branch 2 T 5 (.halt5 0 T 6) (.tcyclerL 3 3 0) (.tcyclerL 1 7 1) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.ctl 0 0 0 inv_17) (.halt5 0 T 6) (.tcyclerL 3 3 0) (.tcyclerL 1 7 1) (.tcyclerR 0 6 0) (.tcyclerL 8 5 0) (.ctl 0 0 0 inv_17)) (.tcyclerL 1 4 1) (.tcyclerR 0 4 0) (.tcyclerR 1 3 0) (.cycler 2 2)) (.branch 2 T 3 (.cycler 0 4) (.tcyclerL 1 3 1) (.tcyclerL 4 1 0) (.tcyclerR 0 4 0) (.tcyclerR 1 3 0) (.tcyclerL 4 1 0) (.branch 1 T 5 (.cycler 0 6) (.tcyclerL 1 5 1) (.tcyclerL 6 1 0) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.tcyclerL 6 1 0) (.cycler 4 2) (.halt5 0 T 8) (.tcyclerL 6 1 0) (.tcyclerR 0 6 0) (.halt5 0 T 9) (.cycler 2 4)) (.branch 1 T 6 (.cycler 4 4) (.tcyclerL 1 6 1) (.tcyclerL 7 1 0) (.halt5 0 T 7) (.tcyclerR 1 7 1) (.cycler 3 4) (.cycler 6 2) (.tcyclerL 4 3 1) (.tcyclerL 7 1 0) (.halt5 0 T 7) (.tcyclerR 5 5 1) (.cycler 5 2)) (.tcyclerL 4 1 0) (.tcyclerR 0 4 0) (.tcyclerR 1 3 0) (.cycler 2 2)) (.tcyclerR 0 3 0) (.tcyclerR 1 2 0) (.tcyclerR 2 1 0) (.branch 0 T 3 (.branch 2 T 6 (.cycler 0 8) (.halt5 1 T 7) (.halt5 1 T 10) (.tcyclerR 0 7 0) (.tcyclerR 1 6 1) (.halt5 1 T 9) (.cycler 3 4) (.halt5 1 T 7) (.halt5 1 T 10) (.tcyclerR 0 7 0) (.ctl 9 11 0 inv_18) (.ctl 1 2 0 inv_19)) (.tcyclerL 1 3 1) (.branch 1 T 6 (.tcyclerL 0 7 2) (.tcyclerL 1 6 1) (.tcyclerL 4 3 0) (.tcyclerR 0 9 1) (.halt5 2 T 8) (.halt5 2 T 10) (.cycler 5 2) (.halt5 2 T 8) (.tcyclerL 4 3 0) (.ctl 4 4 0 inv_20) (.halt5 2 T 8) (.tcyclerL 2 5 0)) (.tcyclerR 0 5 0) (.branch 1 T 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 4 3 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 4 3 0) (.cycler 4 2) (.halt5 2 T 6) (.tcyclerL 4 3 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.branch 2 T 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.halt5 1 T 7) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.halt5 1 T 7) (.halt5 1 T 6) (.halt5 1 T 7) (.halt5 1 T 7) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.branch 1 T 5 (.halt5 2 T 8) (.tcyclerL 1 5 1) (.tcyclerL 4 3 1) (.tcyclerR 0 9 0) (.tcyclerR 1 6 1) (.halt5 2 T 6) (.cycler 4 2) (.halt5 2 T 7) (.tcyclerL 4 3 1) (.cycler 3 4) (.ctl 0 1 0 inv_21) (.halt5 2 T 6)) (.branch 2 T 5 (.tcyclerL 3 3 0) (.halt5 1 T 6) (.halt5 1 T 9) (.tcyclerR 0 9 0) (.halt5 1 T 6) (.halt5 1 T 9) (.tcyclerL 3 3 0) (.halt5 1 T 6) (.halt5 1 T 9) (.halt5 1 T 7) (.halt5 1 T 6) (.halt5 1 T 9)) (.branch 1 T 6 (.halt5 2 T 9) (.tcyclerL 1 6 1) (.tcyclerL 4 3 0) (.cycler 3 4) (.tcyclerR 1 8 2) (.halt5 2 T 7) (.cycler 5 2) (.halt5 2 T 8) (.tcyclerL 4 3 0) (.halt5 2 T 8) (.halt5 2 T 12) (.halt5 2 T 7)) (.tcyclerR 0 5 0) (.branch 1 T 4 (.tcyclerR 1 5 0) (.tcyclerL 1 5 1) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 4 3 0) (.cycler 3 2) (.halt5 2 T 7) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.branch 2 T 4 (.cycler 2 4) (.halt5 1 T 5) (.halt5 1 T 8) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.halt5 1 T 7) (.cycler 3 2) (.halt5 1 T 5) (.halt5 1 T 8) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1))) (.branch 1 T 3 (.branch 2 T 6 (.halt5 0 T 7) (.cycler 0 8) (.tcyclerL 5 4 1) (.tcyclerR 0 7 0) (.tcyclerR 1 6 1) (.tcyclerR 5 3 0) (.halt5 0 T 7) (.cycler 3 4) (.tcyclerL 5 4 1) (.tcyclerR 0 7 0) (.halt5 0 T 10) (.halt5 0 T 9)) (.tcyclerL 1 3 1) (.branch 2 T 6 (.halt5 0 T 7) (.tcyclerL 3 4 0) (.tcyclerL 4 4 0) (.tcyclerR 0 12 1) (.ctl 0 0 0 inv_22) (.tcyclerR 10 3 0) (.halt5 0 T 7) (.tcyclerL 3 4 0) (.tcyclerL 4 4 0) (.tcyclerL 2 12 0) (.tcyclerR 6 6 0) (.tcyclerL 2 8 0)) (.branch 0 T 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.halt5 2 T 7) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.halt5 2 T 7) (.tcyclerR 0 7 0) (.halt5 2 T 6) (.halt5 2 T 7) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.tcyclerR 1 4 0) (.branch 2 T 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 4 4 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 4 3 0) (.halt5 0 T 10) (.cycler 3 4) (.tcyclerL 4 4 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.cycler 3 2) (.branch 2 T 5 (.halt5 0 T 6) (.tcyclerL 3 3 0) (.tcyclerL 4 4 1) (.halt5 0 T 6) (.tcyclerR 1 8 1) (.tcyclerR 6 3 0) (.halt5 0 T 6) (.tcyclerL 3 3 0) (.tcyclerL 4 4 1) (.halt5 0 T 6) (.tcyclerL 3 5 1) (.ctl 0 0 0 inv_23)) (.branch 2 T 6 (.halt5 0 T 7) (.tcyclerL 3 4 0) (.tcyclerL 4 4 0) (.halt5 0 T 7) (.tcyclerL 2 6 0) (.tcyclerR 8 3 0) (.halt5 0 T 7) (.tcyclerL 3 4 0) (.tcyclerL 4 4 0) (.halt5 0 T 7) (.cycler 6 2) (.tcyclerR 6 5 0)) (.branch 0 T 4 (.cycler 0 6) (.tcyclerR 0 6 0) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.halt5 2 T 7) (.cycler 3 4) (.cycler 3 2) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.tcyclerR 1 4 0) (.branch 2 T 4 (.halt5 0 T 5) (.cycler 2 4) (.tcyclerL 4 4 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 4 3 0) (.halt5 0 T 5) (.cycler 3 2) (.tcyclerL 4 4 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1))) (.branch 2 T 3 (.branch 0 T 7 (.cycler 0 8) (.tcyclerL 1 7 1) (.tcyclerL 8 1 0) (.tcyclerR 0 8 0) (.tcyclerR 1 7 1) (.tcyclerL 8 1 0) (.halt5 1 T 9) (.tcyclerL 5 3 1) (.tcyclerL 8 1 0) (.tcyclerR 0 8 0) (.tcyclerR 5 7 0) (.cycler 2 6)) (.tcyclerL 1 3 1) (.tcyclerL 4 1 0) (.branch 0 T 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 5 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerL 5 1 0) (.halt5 1 T 6) (.tcyclerR 0 7 0) (.tcyclerL 5 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.branch 1 T 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 5 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerL 5 1 0) (.cycler 4 2) (.tcyclerR 1 6 0) (.tcyclerL 5 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.tcyclerL 5 1 0) (.branch 1 T 5 (.halt5 0 T 9) (.tcyclerL 1 5 1) (.tcyclerL 6 1 0) (.halt5 0 T 6) (.tcyclerR 1 6 1) (.tcyclerL 9 1 0) (.cycler 4 2) (.halt5 0 T 8) (.tcyclerL 6 1 0) (.halt5 0 T 6) (.halt5 0 T 10) (.halt5 0 T 7)) (.branch 1 T 6 (.cycler 4 4) (.tcyclerL 1 6 1) (.tcyclerL 7 1 0) (.halt5 0 T 7) (.tcyclerR 1 8 1) (.cycler 3 4) (.cycler 6 2) (.tcyclerL 4 3 1) (.tcyclerL 7 1 0) (.halt5 0 T 7) (.tcyclerR 5 6 1) (.cycler 5 2)) (.tcyclerL 4 1 0) (.branch 0 T 4 (.cycler 0 6) (.halt5 1 T 5) (.tcyclerR 0 6 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 0 10 0) (.halt5 1 T 7) (.halt5 1 T 5) (.cycler 3 2) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.branch 1 T 4 (.halt5 0 T 5) (.tcyclerL 1 5 1) (.tcyclerR 1 5 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 1 9 0) (.halt5 0 T 5) (.tcyclerL 4 5 0) (.cycler 3 2) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.tcyclerR 2 3 1)) (.tcyclerR 0 3 0) (.tcyclerR 1 2 0) (.tcyclerR 2 1 0))
private lemma cert_ok_0_11 : checkTree (initPTM2 false ⟨true, .right, 2⟩) cert_0_11 = true := by rfl
private def cert_1_0 : ProofTree := (.branch 0 T 2 (.tcyclerL 0 3 1) (.tcyclerL 0 4 1) (.branch 2 F 3 (.tcyclerL 0 4 1) (.tcyclerL 0 5 1) (.tcyclerL 3 1 0) (.cycler 0 4) (.tcyclerL 0 5 1) (.tcyclerR 3 1 0) (.branch 1 T 5 (.tcyclerL 2 4 0) (.tcyclerL 0 8 1) (.halt5 2 T 6) (.ctl 4 0 0 inv_24) (.halt5 2 T 10) (.tcyclerR 3 3 1) (.tcyclerL 2 4 0) (.tcyclerL 0 8 1) (.halt5 2 T 6) (.halt5 2 T 9) (.halt5 2 T 8) (.halt5 2 T 8)) (.tcyclerL 0 5 1) (.tcyclerL 3 1 0) (.branch 2 T 7 (.tcyclerL 0 8 1) (.tcyclerL 0 9 1) (.tcyclerL 3 5 2) (.cycler 0 8) (.tcyclerL 0 9 1) (.tcyclerR 3 5 0) (.halt5 1 T 9) (.tcyclerL 0 9 1) (.tcyclerL 6 3 0) (.cycler 4 4) (.tcyclerL 1 7 0) (.tcyclerR 3 5 0)) (.tcyclerL 1 3 0) (.tcyclerR 3 1 0)) (.tcyclerR 0 3 0) (.cycler 0 4) (.branch 2 F 3 (.cycler 0 4) (.tcyclerL 0 5 1) (.tcyclerL 3 1 0) (.tcyclerR 0 4 0) (.tcyclerR 0 5 0) (.tcyclerR 3 1 0) (.branch 1 T 5 (.cycler 2 4) (.tcyclerL 0 8 1) (.halt5 2 T 6) (.tcyclerR 0 6 0) (.tcyclerR 0 7 0) (.tcyclerR 3 3 1) (.halt5 2 T 7) (.tcyclerL 0 8 1) (.halt5 2 T 6) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.halt5 2 T 8)) (.tcyclerL 0 5 1) (.tcyclerL 3 1 0) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.tcyclerR 3 1 0)) (.branch 1 T 4 (.tcyclerL 2 3 0) (.tcyclerL 0 7 1) (.branch 2 T 5 (.tcyclerL 0 6 1) (.tcyclerL 0 7 1) (.halt5 2 F 6) (.cycler 0 6) (.tcyclerL 0 7 1) (.halt5 2 F 6) (.tcyclerL 3 3 1) (.tcyclerL 0 7 1) (.halt5 2 F 6) (.ctl 1 0 0 inv_25) (.tcyclerL 1 5 0) (.halt5 2 F 6)) (.tcyclerR 0 5 1) (.ctl 0 0 0 inv_26) (.branch 2 F 5 (.halt5 2 T 12) (.tcyclerL 1 5 0) (.halt5 2 T 7) (.tcyclerR 0 6 1) (.tcyclerR 0 7 1) (.tcyclerR 5 1 0) (.tcyclerR 3 3 0) (.tcyclerL 1 5 0) (.halt5 2 T 7) (.halt5 2 T 12) (.tcyclerR 1 5 2) (.tcyclerR 5 1 0)) (.tcyclerL 2 3 0) (.tcyclerL 0 7 1) (.branch 2 T 5 (.tcyclerL 0 6 1) (.tcyclerL 0 7 1) (.halt5 2 F 6) (.cycler 2 4) (.halt5 2 F 7) (.halt5 2 F 7) (.tcyclerL 3 3 1) (.tcyclerL 0 7 1) (.halt5 2 F 6) (.tcyclerL 2 5 0) (.cycler 4 2) (.halt5 2 F 7)) (.tcyclerL 7 5 0) (.ctl 0 0 0 inv_26) (.branch 2 F 5 (.halt5 2 T 10) (.cycler 4 2) (.halt5 2 T 6) (.tcyclerR 0 6 1) (.halt5 2 T 14) (.tcyclerR 5 1 0) (.halt5 2 T 10) (.halt5 2 T 7) (.halt5 2 T 6) (.halt5 2 T 14) (.halt5 2 T 12) (.tcyclerR 5 1 0))) (.tcyclerL 0 4 1) (.branch 2 F 3 (.tcyclerL 0 4 1) (.tcyclerL 0 5 1) (.tcyclerL 3 1 0) (.cycler 2 2) (.branch 1 T 4 (.tcyclerL 0 5 1) (.tcyclerL 0 6 1) (.tcyclerL 0 7 1) (.tcyclerR 0 5 1) (.cycler 0 6) (.tcyclerR 0 7 1) (.tcyclerL 2 5 0) (.tcyclerL 0 6 1) (.cycler 3 2) (.halt5 2 T 8) (.cycler 1 4) (.halt5 2 T 10)) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 0 6 1) (.tcyclerR 5 1 0) (.tcyclerR 0 5 1) (.cycler 0 6) (.tcyclerR 5 1 0) (.halt5 1 T 6) (.tcyclerL 0 6 1) (.cycler 3 2) (.cycler 7 2) (.cycler 1 4) (.tcyclerR 5 1 0)) (.branch 1 T 5 (.tcyclerL 2 4 0) (.tcyclerL 0 8 1) (.halt5 2 T 6) (.tcyclerL 2 6 0) (.ctl 11 9 0 inv_27) (.halt5 2 T 6) (.tcyclerL 2 4 0) (.tcyclerL 0 8 1) (.halt5 2 T 6) (.halt5 2 T 7) (.halt5 2 T 9) (.halt5 2 T 6)) (.tcyclerL 0 5 1) (.tcyclerL 3 1 0) (.branch 2 T 5 (.tcyclerL 0 6 1) (.tcyclerL 0 7 1) (.halt5 1 T 8) (.cycler 2 4) (.halt5 1 T 6) (.tcyclerR 4 6 1) (.halt5 1 T 7) (.tcyclerL 0 7 1) (.tcyclerL 3 3 1) (.cycler 4 2) (.halt5 1 T 6) (.tcyclerR 4 6 1)) (.branch 1 T 4 (.tcyclerL 2 3 0) (.tcyclerL 0 7 1) (.halt5 2 T 5) (.tcyclerR 0 5 1) (.halt5 2 T 9) (.tcyclerR 1 5 2) (.tcyclerL 2 3 0) (.tcyclerL 0 7 1) (.halt5 2 T 5) (.halt5 2 T 8) (.halt5 2 T 7) (.halt5 2 T 8)) (.branch 2 T 4 (.tcyclerL 2 3 0) (.halt5 1 T 5) (.tcyclerR 6 1 0) (.tcyclerR 0 5 1) (.halt5 1 T 10) (.tcyclerR 5 1 0) (.tcyclerL 2 3 0) (.halt5 1 T 5) (.tcyclerL 3 3 1) (.cycler 7 2) (.halt5 1 T 8) (.tcyclerR 5 1 0))) (.tcyclerR 0 3 0) (.cycler 1 2) (.branch 2 F 3 (.cycler 2 2) (.branch 1 T 4 (.tcyclerL 0 5 1) (.tcyclerL 0 6 1) (.tcyclerL 0 7 1) (.tcyclerR 0 5 0) (.cycler 0 6) (.tcyclerL 0 7 1) (.halt5 2 T 8) (.tcyclerL 0 6 1) (.tcyclerL 0 7 1) (.tcyclerR 0 5 0) (.cycler 1 4) (.cycler 3 2)) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 0 6 1) (.tcyclerL 5 1 0) (.tcyclerR 0 5 0) (.cycler 0 6) (.tcyclerL 5 1 0) (.halt5 1 T 6) (.tcyclerL 0 6 1) (.tcyclerL 5 1 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.cycler 3 2)) (.tcyclerR 0 4 0) (.tcyclerR 0 5 0) (.tcyclerR 3 1 0) (.branch 2 T 5 (.cycler 2 4) (.halt5 1 T 6) (.halt5 1 T 9) (.tcyclerR 0 6 0) (.tcyclerR 0 7 0) (.halt5 1 T 8) (.cycler 4 2) (.halt5 1 T 6) (.halt5 1 T 9) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.tcyclerR 3 3 1)) (.branch 1 T 4 (.tcyclerL 0 5 1) (.tcyclerL 0 6 1) (.tcyclerL 0 7 1) (.tcyclerR 2 3 0) (.tcyclerR 0 7 0) (.halt5 2 T 5) (.halt5 2 T 8) (.tcyclerL 0 6 1) (.tcyclerL 0 7 1) (.tcyclerR 2 3 0) (.tcyclerR 1 5 1) (.halt5 2 T 5)) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 0 6 1) (.tcyclerL 5 1 0) (.tcyclerR 2 3 0) (.halt5 1 T 5) (.tcyclerL 6 1 0) (.halt5 1 T 6) (.tcyclerL 0 6 1) (.tcyclerL 5 1 0) (.tcyclerR 2 3 0) (.halt5 1 T 5) (.tcyclerR 3 3 1)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.tcyclerR 3 1 0)))
private lemma cert_ok_1_0 : checkTree (initPTM2 true ⟨false, .left, 0⟩) cert_1_0 = true := by rfl
private def cert_1_1 : ProofTree := (.branch 1 T 2 (.tcyclerL 0 3 1) (.tcyclerL 3 1 0) (.branch 2 F 3 (.tcyclerL 0 4 1) (.tcyclerL 4 1 0) (.tcyclerL 3 1 0) (.cycler 0 4) (.tcyclerL 4 1 0) (.tcyclerR 3 1 0) (.branch 2 T 6 (.tcyclerL 0 7 1) (.tcyclerL 7 1 0) (.tcyclerL 3 4 0) (.tcyclerL 0 7 1) (.tcyclerL 7 1 0) (.cycler 3 4) (.tcyclerL 4 3 1) (.tcyclerL 7 1 0) (.tcyclerL 3 4 0) (.cycler 5 4) (.tcyclerL 1 6 0) (.halt5 0 T 8)) (.tcyclerL 4 1 0) (.tcyclerL 3 1 0) (.branch 2 T 7 (.tcyclerL 0 8 1) (.tcyclerL 8 1 0) (.tcyclerL 3 5 2) (.cycler 0 8) (.tcyclerL 8 1 0) (.tcyclerR 3 5 0) (.tcyclerL 6 3 0) (.tcyclerL 8 1 0) (.halt5 0 T 9) (.cycler 4 4) (.tcyclerL 1 7 0) (.tcyclerR 3 5 0)) (.tcyclerL 1 3 0) (.tcyclerR 3 1 0)) (.tcyclerR 0 3 0) (.tcyclerL 3 1 0) (.branch 2 F 3 (.cycler 0 4) (.tcyclerL 4 1 0) (.tcyclerL 3 1 0) (.tcyclerR 0 4 0) (.tcyclerL 4 1 0) (.tcyclerR 3 1 0) (.tcyclerR 2 3 0) (.tcyclerL 4 1 0) (.tcyclerL 3 1 0) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.tcyclerR 3 1 0)) (.branch 0 T 5 (.tcyclerL 0 6 1) (.tcyclerL 6 1 0) (.branch 2 F 6 (.tcyclerL 0 7 1) (.tcyclerL 7 1 0) (.tcyclerL 6 1 0) (.cycler 3 4) (.tcyclerL 7 1 0) (.halt5 2 T 8) (.tcyclerL 3 4 1) (.tcyclerL 7 1 0) (.tcyclerL 6 1 0) (.halt5 2 T 10) (.tcyclerL 1 6 0) (.halt5 2 T 8)) (.tcyclerR 0 7 1) (.cycler 2 4) (.branch 2 T 6 (.tcyclerL 0 7 1) (.tcyclerL 7 1 0) (.halt5 2 F 7) (.tcyclerR 0 7 1) (.tcyclerL 7 1 0) (.halt5 2 F 7) (.cycler 3 4) (.tcyclerL 7 1 0) (.halt5 2 F 7) (.tcyclerR 4 5 1) (.cycler 1 6) (.halt5 2 F 7)) (.tcyclerL 3 3 1) (.tcyclerL 6 1 0) (.branch 2 F 6 (.tcyclerL 0 7 1) (.tcyclerL 7 1 0) (.tcyclerL 6 1 0) (.cycler 5 2) (.tcyclerL 2 5 0) (.halt5 2 T 7) (.tcyclerL 3 4 1) (.tcyclerL 7 1 0) (.tcyclerL 6 1 0) (.halt5 2 T 8) (.tcyclerL 4 3 0) (.halt5 2 T 7)) (.tcyclerR 4 5 1) (.cycler 4 2) (.branch 2 T 6 (.halt5 2 F 8) (.tcyclerL 2 5 0) (.halt5 2 F 8) (.tcyclerR 0 7 1) (.tcyclerL 1 7 0) (.halt5 2 F 7) (.cycler 5 2) (.tcyclerL 2 5 0) (.halt5 2 F 8) (.tcyclerR 4 5 1) (.cycler 4 4) (.halt5 2 F 7))) (.tcyclerL 3 1 0) (.branch 2 F 3 (.tcyclerL 0 4 1) (.tcyclerL 4 1 0) (.tcyclerL 3 1 0) (.branch 0 T 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.cycler 0 6) (.tcyclerR 0 5 1) (.tcyclerL 5 1 0) (.tcyclerR 0 6 1) (.halt5 2 T 7) (.tcyclerL 5 1 0) (.cycler 3 2) (.halt5 2 T 8) (.cycler 1 4) (.tcyclerR 0 6 1)) (.cycler 2 2) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.tcyclerR 5 1 0) (.tcyclerR 0 5 1) (.tcyclerL 5 1 0) (.tcyclerR 5 1 0) (.tcyclerL 4 3 0) (.tcyclerL 5 1 0) (.cycler 3 2) (.halt5 0 T 9) (.cycler 1 4) (.tcyclerR 5 1 0)) (.branch 2 T 6 (.tcyclerL 0 7 1) (.tcyclerL 7 1 0) (.tcyclerL 3 4 0) (.halt5 0 T 7) (.tcyclerL 2 5 0) (.tcyclerR 7 5 0) (.tcyclerL 4 3 1) (.tcyclerL 7 1 0) (.tcyclerL 3 4 0) (.halt5 0 T 7) (.cycler 5 2) (.halt5 0 T 10)) (.tcyclerL 4 1 0) (.tcyclerL 3 1 0) (.branch 0 T 4 (.tcyclerL 0 6 1) (.tcyclerL 2 3 0) (.halt5 2 T 5) (.tcyclerR 0 5 1) (.tcyclerL 1 5 0) (.halt5 2 T 9) (.halt5 2 T 8) (.tcyclerL 2 3 0) (.halt5 2 T 5) (.halt5 2 T 8) (.halt5 2 T 7) (.halt5 2 T 9)) (.branch 2 T 5 (.tcyclerL 0 6 1) (.tcyclerL 6 1 0) (.tcyclerL 1 6 0) (.halt5 0 T 6) (.cycler 2 4) (.tcyclerR 1 7 2) (.tcyclerL 4 3 0) (.tcyclerL 6 1 0) (.tcyclerL 3 3 1) (.halt5 0 T 6) (.cycler 4 2) (.tcyclerR 4 5 1)) (.branch 2 T 4 (.halt5 0 T 5) (.tcyclerL 2 3 0) (.tcyclerR 6 1 0) (.tcyclerR 0 5 1) (.tcyclerL 1 5 0) (.tcyclerR 5 1 0) (.halt5 0 T 5) (.tcyclerL 2 3 0) (.tcyclerL 3 3 1) (.halt5 0 T 9) (.cycler 6 2) (.tcyclerR 5 1 0))) (.tcyclerR 0 3 0) (.cycler 1 2) (.branch 2 F 3 (.branch 0 T 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.tcyclerL 0 6 1) (.tcyclerR 0 5 0) (.tcyclerL 5 1 0) (.cycler 0 6) (.halt5 2 T 12) (.tcyclerL 5 1 0) (.tcyclerL 0 6 1) (.tcyclerR 0 5 0) (.cycler 1 4) (.cycler 3 2)) (.cycler 2 2) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.tcyclerL 5 1 0) (.tcyclerR 0 5 0) (.tcyclerL 5 1 0) (.tcyclerL 5 1 0) (.halt5 0 T 9) (.tcyclerL 5 1 0) (.tcyclerL 5 1 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.cycler 3 2)) (.tcyclerR 0 4 0) (.cycler 1 4) (.tcyclerR 3 1 0) (.branch 0 T 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.halt5 2 T 10) (.tcyclerR 0 6 0) (.tcyclerR 2 3 0) (.halt5 2 T 5) (.halt5 2 T 7) (.tcyclerL 5 1 0) (.halt5 2 T 8) (.tcyclerR 0 6 0) (.tcyclerR 2 3 0) (.halt5 2 T 5)) (.branch 2 T 5 (.halt5 0 T 6) (.cycler 2 4) (.tcyclerL 8 1 0) (.tcyclerR 0 6 0) (.cycler 1 6) (.ctl 0 0 0 inv_28) (.halt5 0 T 6) (.cycler 4 2) (.tcyclerL 8 1 0) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.tcyclerR 3 3 1)) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.tcyclerL 5 1 0) (.halt5 0 T 5) (.tcyclerR 2 3 0) (.tcyclerL 6 1 0) (.halt5 0 T 8) (.tcyclerL 5 1 0) (.tcyclerL 5 1 0) (.halt5 0 T 5) (.tcyclerR 2 3 0) (.tcyclerR 3 3 1)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.tcyclerR 3 1 0)))
private lemma cert_ok_1_1 : checkTree (initPTM2 true ⟨false, .left, 1⟩) cert_1_1 = true := by rfl
private def cert_1_2 : ProofTree := (.branch 2 T 2 (.tcyclerL 0 3 1) (.branch 2 F 4 (.tcyclerL 0 5 1) (.tcyclerL 3 2 0) (.tcyclerL 4 1 0) (.tcyclerL 0 5 1) (.cycler 3 2) (.tcyclerR 4 1 0) (.branch 1 T 6 (.halt5 0 T 7) (.tcyclerL 3 5 0) (.tcyclerL 2 5 0) (.tcyclerL 1 9 0) (.halt5 0 T 9) (.tcyclerR 4 3 1) (.halt5 0 T 7) (.tcyclerL 3 5 0) (.tcyclerL 2 5 0) (.cycler 6 4) (.tcyclerL 1 9 0) (.halt5 0 T 8)) (.tcyclerL 3 2 0) (.tcyclerL 4 1 0) (.branch 1 T 8 (.tcyclerL 0 9 1) (.tcyclerL 3 6 1) (.tcyclerL 4 5 2) (.tcyclerL 0 9 1) (.cycler 3 6) (.tcyclerR 4 5 0) (.halt5 0 T 11) (.tcyclerL 8 6 0) (.halt5 0 T 10) (.cycler 5 4) (.tcyclerL 1 8 0) (.tcyclerR 4 5 0)) (.tcyclerL 1 4 0) (.tcyclerR 4 1 0)) (.branch 2 F 3 (.tcyclerL 0 4 1) (.tcyclerL 3 2 0) (.tcyclerL 3 1 0) (.cycler 0 4) (.cycler 3 2) (.tcyclerR 3 1 0) (.branch 1 T 5 (.halt5 0 T 6) (.tcyclerL 3 5 0) (.tcyclerL 2 4 0) (.halt5 0 T 10) (.halt5 0 T 8) (.tcyclerR 3 3 1) (.halt5 0 T 6) (.tcyclerL 3 5 0) (.tcyclerL 2 4 0) (.tcyclerL 2 8 1) (.tcyclerL 2 6 0) (.halt5 0 T 7)) (.tcyclerL 3 2 0) (.tcyclerL 3 1 0) (.tcyclerL 2 5 1) (.tcyclerL 1 3 0) (.tcyclerR 3 1 0)) (.tcyclerR 0 3 0) (.branch 2 F 4 (.tcyclerL 0 5 1) (.tcyclerL 3 2 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.cycler 3 2) (.tcyclerR 4 1 0) (.branch 1 T 6 (.halt5 0 T 7) (.tcyclerL 3 5 0) (.tcyclerL 2 5 1) (.tcyclerR 0 7 1) (.halt5 0 T 9) (.tcyclerR 4 3 1) (.halt5 0 T 7) (.tcyclerL 3 5 0) (.tcyclerL 4 5 0) (.halt5 0 T 12) (.halt5 0 T 11) (.halt5 0 T 8)) (.tcyclerL 3 2 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerR 4 1 0)) (.branch 2 F 3 (.cycler 0 4) (.tcyclerL 3 2 0) (.tcyclerL 3 1 0) (.tcyclerR 0 4 0) (.cycler 3 2) (.tcyclerR 3 1 0) (.branch 1 T 5 (.halt5 0 T 6) (.tcyclerL 3 5 0) (.cycler 2 4) (.tcyclerR 0 6 0) (.halt5 0 T 8) (.tcyclerR 3 3 1) (.halt5 0 T 6) (.tcyclerL 3 5 0) (.tcyclerR 2 5 0) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.halt5 0 T 7)) (.tcyclerL 3 2 0) (.tcyclerL 3 1 0) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.tcyclerR 3 1 0)) (.branch 1 T 4 (.branch 0 T 5 (.tcyclerL 0 6 1) (.halt5 2 F 7) (.halt5 2 F 6) (.cycler 0 6) (.halt5 2 F 7) (.halt5 2 F 6) (.tcyclerL 3 3 1) (.halt5 2 F 7) (.halt5 2 F 6) (.tcyclerR 5 5 0) (.tcyclerL 1 5 0) (.halt5 2 F 6)) (.branch 2 F 7 (.tcyclerL 0 8 1) (.tcyclerL 6 2 0) (.tcyclerL 7 1 0) (.tcyclerL 0 8 1) (.cycler 6 2) (.tcyclerR 7 1 0) (.tcyclerL 3 5 1) (.tcyclerL 6 2 0) (.tcyclerL 7 1 0) (.halt5 0 T 11) (.tcyclerL 1 7 0) (.tcyclerR 7 1 0)) (.tcyclerL 2 3 0) (.tcyclerR 0 5 1) (.branch 2 F 6 (.halt5 0 T 7) (.tcyclerL 8 2 0) (.tcyclerL 2 5 1) (.tcyclerR 0 7 1) (.cycler 5 2) (.tcyclerR 6 1 0) (.halt5 0 T 7) (.tcyclerL 9 2 0) (.ctl 6 0 0 inv_29) (.halt5 0 T 10) (.halt5 0 T 9) (.tcyclerR 6 1 0)) (.branch 2 F 5 (.halt5 0 T 9) (.tcyclerL 1 5 0) (.tcyclerL 2 5 1) (.tcyclerR 0 6 1) (.cycler 5 2) (.tcyclerR 5 1 0) (.tcyclerR 3 3 0) (.tcyclerL 1 5 0) (.halt5 0 T 19) (.halt5 0 T 9) (.tcyclerR 1 5 2) (.tcyclerR 5 1 0)) (.branch 0 T 5 (.tcyclerL 0 6 1) (.halt5 2 F 7) (.halt5 2 F 6) (.tcyclerR 0 7 1) (.cycler 3 4) (.cycler 2 4) (.tcyclerL 3 3 1) (.halt5 2 F 7) (.halt5 2 F 6) (.tcyclerR 5 5 0) (.cycler 4 2) (.cycler 5 2)) (.branch 2 F 7 (.tcyclerL 0 8 1) (.tcyclerL 6 2 0) (.tcyclerL 7 1 0) (.tcyclerL 3 5 1) (.cycler 6 2) (.tcyclerL 2 7 0) (.tcyclerL 3 5 1) (.tcyclerL 6 2 0) (.tcyclerL 7 1 0) (.tcyclerL 4 6 0) (.tcyclerL 1 7 0) (.halt5 0 T 10)) (.tcyclerL 2 3 0) (.branch 0 T 8 (.tcyclerL 0 10 2) (.tcyclerR 3 7 0) (.ctl 9 4 0 inv_30) (.tcyclerR 0 10 1) (.tcyclerR 4 5 0) (.tcyclerR 2 7 1) (.tcyclerL 8 5 0) (.cycler 8 2) (.halt5 2 F 15) (.tcyclerR 5 5 1) (.tcyclerR 4 5 0) (.cycler 7 2)) (.branch 0 T 7 (.tcyclerL 0 8 1) (.halt5 2 F 9) (.halt5 2 F 8) (.tcyclerR 0 9 1) (.cycler 1 8) (.cycler 2 6) (.ctl 1 0 0 inv_31) (.halt5 2 F 9) (.halt5 2 F 8) (.tcyclerR 5 5 2) (.cycler 4 4) (.cycler 6 2)) (.branch 2 F 5 (.halt5 0 T 6) (.cycler 4 2) (.halt5 0 T 7) (.tcyclerR 0 6 1) (.cycler 5 2) (.tcyclerR 5 1 0) (.halt5 0 T 6) (.halt5 0 T 8) (.halt5 0 T 7) (.halt5 0 T 9) (.halt5 0 T 8) (.tcyclerR 5 1 0))) (.branch 2 F 4 (.tcyclerL 0 5 1) (.tcyclerL 3 2 0) (.tcyclerL 4 1 0) (.branch 1 T 6 (.halt5 0 T 7) (.tcyclerL 0 10 1) (.tcyclerL 2 5 0) (.ctl 4 4 0 inv_32) (.ctl 0 2 0 inv_33) (.tcyclerR 0 8 2) (.halt5 0 T 7) (.tcyclerL 3 5 1) (.tcyclerL 2 5 0) (.halt5 0 T 11) (.cycler 6 4) (.cycler 12 2)) (.cycler 3 2) (.cycler 2 4) (.branch 1 T 6 (.halt5 0 T 7) (.tcyclerL 3 5 0) (.tcyclerL 2 5 0) (.ctl 4 4 0 inv_32) (.halt5 0 T 9) (.tcyclerL 2 12 0) (.halt5 0 T 7) (.tcyclerL 3 5 0) (.tcyclerL 2 5 0) (.halt5 0 T 13) (.cycler 6 4) (.halt5 0 T 8)) (.tcyclerL 3 2 0) (.tcyclerL 4 1 0) (.branch 1 T 6 (.halt5 0 T 7) (.tcyclerL 8 6 0) (.tcyclerL 4 5 2) (.halt5 0 T 13) (.tcyclerR 6 7 0) (.tcyclerR 2 10 2) (.halt5 0 T 7) (.tcyclerL 3 6 1) (.halt5 0 T 10) (.halt5 0 T 11) (.cycler 6 4) (.cycler 10 2)) (.tcyclerL 1 4 0) (.branch 1 T 7 (.halt5 0 T 8) (.ctl 0 0 0 inv_34) (.tcyclerL 2 6 0) (.halt5 0 T 8) (.tcyclerR 10 1 0) (.tcyclerL 1 8 0) (.halt5 0 T 8) (.tcyclerL 3 6 1) (.tcyclerL 2 6 0) (.halt5 0 T 8) (.cycler 6 4) (.cycler 6 2))) (.branch 2 F 3 (.tcyclerL 0 4 1) (.tcyclerL 3 2 0) (.tcyclerL 3 1 0) (.branch 0 T 4 (.tcyclerL 0 5 1) (.tcyclerL 0 7 1) (.cycler 0 6) (.tcyclerR 0 5 1) (.tcyclerR 0 7 1) (.tcyclerR 0 6 1) (.halt5 1 T 6) (.halt5 1 T 8) (.cycler 3 2) (.ctl 0 1 0 inv_35) (.cycler 1 4) (.tcyclerR 0 6 1)) (.branch 1 T 4 (.tcyclerL 0 5 1) (.cycler 5 2) (.cycler 5 2) (.tcyclerR 0 5 1) (.cycler 5 2) (.cycler 5 2) (.halt5 0 T 7) (.cycler 5 2) (.cycler 3 2) (.halt5 0 T 11) (.cycler 1 4) (.cycler 5 2)) (.cycler 2 2) (.branch 1 T 5 (.halt5 0 T 6) (.tcyclerL 3 5 0) (.tcyclerL 2 4 0) (.halt5 0 T 6) (.halt5 0 T 13) (.halt5 0 T 8) (.halt5 0 T 6) (.tcyclerL 3 5 0) (.tcyclerL 2 4 0) (.halt5 0 T 6) (.ctl 1 0 0 inv_36) (.tcyclerL 2 6 0)) (.tcyclerL 3 2 0) (.tcyclerL 3 1 0) (.branch 0 T 4 (.tcyclerL 0 6 1) (.halt5 1 T 5) (.tcyclerL 2 3 0) (.tcyclerR 0 5 1) (.halt5 1 T 14) (.tcyclerR 2 10 1) (.halt5 1 T 7) (.halt5 1 T 5) (.tcyclerL 2 3 0) (.ctl 0 1 0 inv_37) (.halt5 1 T 10) (.tcyclerL 9 5 0)) (.branch 1 T 4 (.halt5 0 T 5) (.tcyclerL 1 7 0) (.tcyclerL 2 3 0) (.tcyclerR 0 5 1) (.ctl 0 0 0 inv_38) (.tcyclerR 1 5 2) (.halt5 0 T 5) (.tcyclerL 1 7 0) (.tcyclerL 2 3 0) (.halt5 0 T 12) (.ctl 0 0 0 inv_38) (.tcyclerL 7 5 0)) (.tcyclerL 2 3 0)) (.tcyclerR 0 3 0) (.cycler 1 2) (.branch 2 F 3 (.branch 0 T 4 (.tcyclerL 0 5 1) (.tcyclerL 0 7 1) (.tcyclerL 0 6 1) (.tcyclerR 0 5 0) (.tcyclerL 0 7 1) (.cycler 0 6) (.halt5 1 T 6) (.tcyclerL 0 7 1) (.tcyclerL 0 6 1) (.tcyclerR 0 5 0) (.cycler 1 4) (.cycler 3 2)) (.branch 1 T 4 (.tcyclerL 0 5 1) (.tcyclerL 5 2 0) (.tcyclerL 5 2 0) (.tcyclerR 0 5 0) (.tcyclerL 5 2 0) (.tcyclerL 5 2 0) (.halt5 0 T 7) (.tcyclerL 5 2 0) (.tcyclerL 5 2 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.cycler 3 2)) (.cycler 2 2) (.tcyclerR 0 4 0) (.cycler 3 2) (.tcyclerR 3 1 0) (.branch 0 T 4 (.tcyclerL 0 5 1) (.halt5 1 T 8) (.halt5 1 T 7) (.tcyclerR 0 6 0) (.halt5 1 T 5) (.tcyclerR 2 3 0) (.halt5 1 T 6) (.halt5 1 T 8) (.halt5 1 T 7) (.tcyclerR 0 6 0) (.halt5 1 T 5) (.tcyclerR 2 3 0)) (.branch 1 T 4 (.tcyclerL 0 5 1) (.tcyclerL 5 2 0) (.tcyclerL 5 2 0) (.halt5 0 T 5) (.tcyclerL 6 2 0) (.tcyclerR 2 3 0) (.halt5 0 T 7) (.tcyclerL 5 2 0) (.tcyclerL 5 2 0) (.halt5 0 T 5) (.tcyclerR 1 5 1) (.tcyclerR 2 3 0)) (.tcyclerR 2 3 0) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.tcyclerR 3 1 0)))
private lemma cert_ok_1_2 : checkTree (initPTM2 true ⟨false, .left, 2⟩) cert_1_2 = true := by rfl
private def cert_1_3 : ProofTree := (.tcyclerR 0 2 0)
private lemma cert_ok_1_3 : checkTree (initPTM2 true ⟨false, .right, 0⟩) cert_1_3 = true := by rfl
private def cert_1_4 : ProofTree := (.tcyclerR 1 1 0)
private lemma cert_ok_1_4 : checkTree (initPTM2 true ⟨false, .right, 1⟩) cert_1_4 = true := by rfl
private def cert_1_5 : ProofTree := (.branch 2 F 2 (.tcyclerR 0 3 0) (.cycler 1 2) (.branch 2 T 4 (.tcyclerL 0 5 2) (.tcyclerL 6 1 0) (.tcyclerL 5 1 0) (.tcyclerR 0 5 0) (.tcyclerL 6 1 0) (.tcyclerL 5 1 0) (.branch 1 T 6 (.halt5 0 T 7) (.tcyclerL 9 1 0) (.tcyclerL 4 3 0) (.tcyclerR 0 7 1) (.tcyclerL 2 7 0) (.tcyclerL 2 5 0) (.halt5 0 T 7) (.tcyclerL 4 5 0) (.tcyclerL 4 3 0) (.halt5 0 T 12) (.halt5 0 T 11) (.halt5 0 T 9)) (.cycler 4 2) (.tcyclerL 5 1 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.cycler 3 2)) (.tcyclerR 0 3 0) (.tcyclerR 1 2 0) (.tcyclerR 2 1 0) (.branch 1 T 4 (.branch 0 T 5 (.tcyclerL 0 7 2) (.tcyclerL 0 7 2) (.halt5 2 T 6) (.tcyclerR 0 6 0) (.tcyclerR 1 5 0) (.cycler 2 4) (.tcyclerL 6 3 0) (.halt5 2 T 9) (.halt5 2 T 6) (.tcyclerR 0 6 0) (.tcyclerR 1 5 0) (.halt5 2 T 8)) (.tcyclerL 5 5 0) (.branch 2 T 5 (.halt5 0 T 6) (.tcyclerL 7 5 0) (.tcyclerL 6 4 0) (.tcyclerR 0 6 0) (.tcyclerR 1 5 0) (.cycler 2 4) (.halt5 0 T 6) (.cycler 10 2) (.tcyclerL 6 4 0) (.tcyclerR 0 6 0) (.tcyclerR 1 5 0) (.halt5 0 T 7)) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1) (.branch 0 T 5 (.tcyclerL 0 7 2) (.tcyclerL 7 5 1) (.halt5 2 T 6) (.tcyclerR 0 7 0) (.cycler 3 4) (.halt5 2 T 6) (.tcyclerL 6 3 0) (.halt5 2 T 11) (.halt5 2 T 6) (.tcyclerR 0 7 0) (.cycler 4 2) (.halt5 2 T 6)) (.branch 2 T 8 (.ctl 2 0 0 inv_39) (.tcyclerL 5 7 0) (.tcyclerL 5 6 0) (.halt5 0 T 9) (.tcyclerR 9 10 1) (.tcyclerR 9 7 0) (.tcyclerL 5 5 0) (.cycler 7 2) (.tcyclerL 5 6 0) (.halt5 0 T 9) (.cycler 5 4) (.halt5 0 T 12)) (.branch 2 T 5 (.halt5 0 T 6) (.tcyclerL 7 5 0) (.tcyclerL 6 4 0) (.halt5 0 T 6) (.halt5 0 T 8) (.tcyclerR 2 5 1) (.halt5 0 T 6) (.cycler 10 2) (.tcyclerL 6 4 0) (.halt5 0 T 6) (.cycler 4 2) (.halt5 0 T 8)) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.branch 0 T 6 (.tcyclerL 0 9 3) (.halt5 2 T 17) (.halt5 2 T 7) (.tcyclerR 0 8 0) (.tcyclerR 4 3 0) (.halt5 2 T 7) (.halt5 2 T 11) (.halt5 2 T 8) (.halt5 2 T 7) (.tcyclerR 0 8 0) (.tcyclerR 4 3 0) (.halt5 2 T 7))) (.branch 2 T 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.branch 1 T 6 (.tcyclerL 3 5 1) (.tcyclerL 8 3 0) (.tcyclerL 7 3 0) (.halt5 0 T 7) (.tcyclerL 9 3 0) (.tcyclerL 7 3 0) (.halt5 0 T 9) (.tcyclerL 7 3 1) (.tcyclerL 7 3 0) (.halt5 0 T 7) (.tcyclerR 1 7 1) (.tcyclerL 8 3 0)) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1) (.branch 1 T 6 (.halt5 0 T 7) (.tcyclerL 7 7 0) (.halt5 0 T 8) (.tcyclerR 0 7 0) (.tcyclerR 1 6 0) (.tcyclerR 2 5 1) (.halt5 0 T 7) (.tcyclerL 7 5 0) (.halt5 0 T 8) (.tcyclerR 0 7 0) (.tcyclerR 1 6 0) (.halt5 0 T 10)) (.cycler 3 2) (.branch 1 T 6 (.tcyclerL 3 5 1) (.tcyclerL 8 3 0) (.tcyclerL 7 3 0) (.halt5 0 T 7) (.tcyclerL 10 3 0) (.tcyclerL 7 3 0) (.halt5 0 T 9) (.tcyclerL 7 3 1) (.tcyclerL 7 3 0) (.halt5 0 T 7) (.tcyclerR 1 8 1) (.tcyclerL 8 3 0)) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.branch 1 T 6 (.tcyclerR 3 5 0) (.ctl 0 0 0 inv_40) (.tcyclerL 7 5 0) (.halt5 0 T 7) (.tcyclerR 1 7 0) (.tcyclerR 4 3 0) (.halt5 0 T 9) (.ctl 0 0 0 inv_40) (.tcyclerR 13 5 0) (.halt5 0 T 7) (.tcyclerR 1 7 0) (.tcyclerR 4 3 0))) (.branch 2 T 4 (.branch 0 T 16 (.tcyclerL 0 18 3) (.halt5 1 T 17) (.tcyclerL 0 18 3) (.halt5 1 T 18) (.tcyclerR 6 11 0) (.ctl 0 2 0 inv_41) (.halt5 1 T 19) (.halt5 1 T 17) (.tcyclerL 27 1 0) (.halt5 1 T 18) (.tcyclerR 6 11 0) (.ctl 0 2 0 inv_42)) (.tcyclerL 6 1 0) (.tcyclerL 5 1 0) (.branch 0 T 5 (.tcyclerR 0 9 0) (.tcyclerL 7 1 0) (.tcyclerL 6 1 0) (.tcyclerR 0 7 0) (.halt5 1 T 6) (.tcyclerR 0 7 0) (.halt5 1 T 7) (.tcyclerR 0 11 0) (.tcyclerL 6 1 0) (.tcyclerR 0 7 0) (.halt5 1 T 6) (.tcyclerR 0 7 0)) (.branch 1 T 5 (.tcyclerR 4 14 0) (.tcyclerL 7 1 0) (.tcyclerL 6 1 0) (.halt5 0 T 6) (.tcyclerL 8 1 0) (.tcyclerL 8 1 0) (.halt5 0 T 8) (.tcyclerL 12 1 0) (.tcyclerL 6 1 0) (.halt5 0 T 6) (.tcyclerR 1 6 1) (.tcyclerR 13 3 0)) (.tcyclerL 7 1 0) (.branch 1 T 6 (.halt5 0 T 7) (.tcyclerL 9 1 0) (.tcyclerL 4 3 0) (.halt5 0 T 7) (.ctl 6 1 0 inv_43) (.halt5 0 T 16) (.halt5 0 T 7) (.tcyclerL 4 5 0) (.tcyclerL 4 3 0) (.halt5 0 T 7) (.halt5 0 T 13) (.halt5 0 T 8)) (.cycler 4 2) (.tcyclerL 5 1 0) (.branch 0 T 5 (.tcyclerL 0 7 2) (.halt5 1 T 6) (.halt5 1 T 8) (.tcyclerR 0 7 0) (.halt5 1 T 6) (.tcyclerR 0 7 0) (.halt5 1 T 8) (.halt5 1 T 6) (.cycler 4 2) (.tcyclerR 0 7 0) (.halt5 1 T 6) (.tcyclerR 0 7 0)) (.branch 1 T 5 (.halt5 0 T 6) (.tcyclerL 8 1 0) (.tcyclerR 1 8 1) (.halt5 0 T 6) (.ctl 0 0 0 inv_44) (.tcyclerR 1 6 1) (.halt5 0 T 6) (.cycler 4 4) (.cycler 4 2) (.halt5 0 T 6) (.tcyclerR 1 6 1) (.tcyclerR 1 6 1)) (.tcyclerR 5 3 0)) (.tcyclerR 0 3 0) (.tcyclerR 1 2 0) (.tcyclerR 2 1 0))
private lemma cert_ok_1_5 : checkTree (initPTM2 true ⟨false, .right, 2⟩) cert_1_5 = true := by rfl
private def cert_1_6 : ProofTree := (.branch 0 T 2 (.tcyclerL 0 3 1) (.branch 1 T 5 (.tcyclerL 2 4 0) (.tcyclerL 3 4 0) (.branch 2 T 6 (.tcyclerL 0 7 1) (.tcyclerL 3 4 0) (.halt5 2 F 7) (.tcyclerL 0 7 1) (.cycler 3 4) (.halt5 2 F 7) (.tcyclerL 4 3 1) (.tcyclerL 3 4 0) (.halt5 2 F 7) (.halt5 2 F 11) (.tcyclerL 1 6 0) (.halt5 2 F 7)) (.ctl 0 0 0 inv_45) (.tcyclerR 9 3 0) (.branch 2 F 6 (.tcyclerL 0 12 1) (.tcyclerL 1 6 0) (.halt5 2 T 8) (.tcyclerR 0 12 2) (.tcyclerR 7 4 0) (.halt5 2 T 7) (.halt5 2 T 9) (.tcyclerL 1 6 0) (.halt5 2 T 8) (.tcyclerR 5 8 0) (.ctl 0 4 0 inv_46) (.halt5 2 T 7)) (.tcyclerL 2 4 0) (.tcyclerL 3 4 0) (.branch 2 T 6 (.tcyclerL 0 7 1) (.tcyclerL 3 4 0) (.halt5 2 F 7) (.tcyclerL 2 5 0) (.halt5 2 F 8) (.halt5 2 F 8) (.tcyclerL 4 3 1) (.tcyclerL 3 4 0) (.halt5 2 F 7) (.halt5 2 F 9) (.cycler 5 2) (.halt5 2 F 8)) (.tcyclerR 5 6 0) (.tcyclerL 1 8 0) (.branch 2 F 6 (.tcyclerL 2 8 0) (.cycler 5 2) (.halt5 2 T 7) (.tcyclerL 1 12 0) (.tcyclerR 7 4 0) (.halt5 2 T 7) (.tcyclerL 2 8 0) (.halt5 2 T 8) (.halt5 2 T 7) (.tcyclerR 5 8 0) (.tcyclerR 5 6 0) (.halt5 2 T 7))) (.branch 2 F 3 (.tcyclerL 0 4 1) (.branch 1 T 6 (.tcyclerL 2 5 0) (.tcyclerL 4 4 0) (.halt5 2 T 7) (.tcyclerL 0 12 1) (.tcyclerR 13 3 0) (.tcyclerL 1 7 0) (.tcyclerL 2 5 0) (.tcyclerL 4 4 0) (.halt5 2 T 7) (.halt5 2 T 10) (.halt5 2 T 9) (.cycler 6 2)) (.tcyclerL 3 1 0) (.branch 1 T 5 (.cycler 0 8) (.tcyclerL 4 4 1) (.halt5 2 T 6) (.tcyclerR 0 6 1) (.tcyclerR 4 3 0) (.tcyclerR 0 7 1) (.cycler 2 4) (.tcyclerL 4 4 1) (.halt5 2 T 6) (.halt5 2 T 9) (.halt5 2 T 8) (.tcyclerR 0 7 1)) (.branch 1 T 6 (.tcyclerL 2 5 0) (.tcyclerL 4 4 0) (.halt5 2 T 7) (.tcyclerR 0 12 1) (.tcyclerR 7 3 0) (.halt5 2 T 7) (.tcyclerL 2 5 0) (.tcyclerL 4 4 0) (.halt5 2 T 7) (.halt5 2 T 8) (.halt5 2 T 10) (.halt5 2 T 7)) (.branch 2 T 5 (.cycler 0 6) (.halt5 1 T 8) (.tcyclerR 6 1 0) (.tcyclerR 0 6 1) (.halt5 1 T 8) (.tcyclerR 6 1 0) (.halt5 1 T 7) (.halt5 1 T 8) (.cycler 4 2) (.halt5 1 T 11) (.tcyclerR 1 5 2) (.tcyclerR 6 1 0)) (.branch 1 T 5 (.tcyclerL 2 4 0) (.tcyclerL 4 4 1) (.halt5 2 T 6) (.ctl 4 0 0 inv_47) (.tcyclerR 9 3 0) (.halt5 2 T 9) (.tcyclerL 2 4 0) (.tcyclerL 4 4 1) (.halt5 2 T 6) (.halt5 2 T 11) (.halt5 2 T 8) (.halt5 2 T 8)) (.branch 1 T 6 (.tcyclerL 2 5 0) (.tcyclerL 4 4 0) (.halt5 2 T 7) (.tcyclerL 2 8 0) (.tcyclerR 11 3 0) (.halt5 2 T 7) (.tcyclerL 2 5 0) (.tcyclerL 4 4 0) (.halt5 2 T 7) (.halt5 2 T 8) (.halt5 2 T 10) (.halt5 2 T 7)) (.tcyclerL 3 1 0) (.branch 1 T 5 (.halt5 2 T 7) (.tcyclerL 6 4 0) (.halt5 2 T 6) (.tcyclerR 0 6 1) (.tcyclerR 4 3 0) (.halt5 2 T 10) (.halt5 2 T 7) (.tcyclerL 6 4 0) (.halt5 2 T 6) (.halt5 2 T 9) (.halt5 2 T 8) (.halt5 2 T 10)) (.tcyclerL 1 3 0) (.branch 2 T 5 (.tcyclerL 0 8 1) (.halt5 1 T 6) (.tcyclerR 8 1 0) (.tcyclerR 0 6 1) (.halt5 1 T 8) (.tcyclerR 6 1 0) (.halt5 1 T 9) (.halt5 1 T 6) (.tcyclerL 6 3 0) (.halt5 1 T 11) (.halt5 1 T 17) (.tcyclerR 6 1 0))) (.tcyclerR 0 4 0) (.branch 1 T 3 (.cycler 0 4) (.tcyclerL 3 4 0) (.branch 2 F 4 (.tcyclerL 0 5 1) (.halt5 2 T 8) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.halt5 2 T 8) (.tcyclerR 4 1 0) (.halt5 2 T 7) (.halt5 2 T 8) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerR 4 1 0)) (.tcyclerR 0 4 0) (.tcyclerR 3 3 0) (.branch 2 F 4 (.tcyclerR 0 5 0) (.cycler 1 8) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.tcyclerR 3 4 0) (.tcyclerR 4 1 0) (.tcyclerR 3 3 0) (.halt5 2 T 8) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0)) (.cycler 2 4) (.tcyclerL 3 4 0) (.branch 2 F 4 (.tcyclerL 0 5 1) (.halt5 2 T 8) (.tcyclerL 4 1 0) (.halt5 2 T 9) (.cycler 3 2) (.halt5 2 T 5) (.halt5 2 T 7) (.halt5 2 T 8) (.tcyclerL 4 1 0) (.halt5 2 T 9) (.halt5 2 T 6) (.halt5 2 T 5)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.branch 2 F 4 (.tcyclerR 3 5 0) (.cycler 3 2) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.tcyclerR 3 4 0) (.tcyclerR 4 1 0) (.tcyclerR 2 3 0) (.halt5 2 T 6) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0))) (.branch 2 T 3 (.cycler 0 4) (.branch 1 T 6 (.halt5 2 F 8) (.tcyclerL 4 4 0) (.tcyclerL 3 4 0) (.tcyclerR 0 7 1) (.tcyclerR 4 3 1) (.halt5 2 F 7) (.tcyclerL 2 5 1) (.tcyclerL 4 4 0) (.tcyclerL 3 4 0) (.tcyclerL 1 13 1) (.tcyclerL 1 9 0) (.halt5 2 F 7)) (.branch 2 F 4 (.tcyclerL 0 5 1) (.halt5 1 T 7) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.halt5 1 T 7) (.tcyclerR 4 1 0) (.halt5 1 T 6) (.halt5 1 T 7) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerR 4 1 0)) (.tcyclerR 0 4 0) (.branch 1 T 6 (.halt5 2 F 8) (.tcyclerL 4 4 0) (.cycler 3 4) (.tcyclerR 0 7 0) (.tcyclerR 4 3 1) (.halt5 2 F 7) (.tcyclerR 2 5 0) (.tcyclerL 4 4 0) (.halt5 2 F 9) (.tcyclerR 0 7 0) (.tcyclerR 1 6 1) (.halt5 2 F 7)) (.branch 2 F 4 (.tcyclerR 0 5 0) (.halt5 1 T 7) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.halt5 1 T 7) (.tcyclerR 4 1 0) (.halt5 1 T 6) (.halt5 1 T 7) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0)) (.branch 1 T 5 (.halt5 2 F 7) (.tcyclerL 4 4 1) (.tcyclerL 3 3 0) (.tcyclerR 0 6 0) (.tcyclerR 4 3 0) (.halt5 2 F 6) (.cycler 2 4) (.tcyclerL 4 4 1) (.tcyclerL 3 3 0) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.halt5 2 F 6)) (.branch 1 T 6 (.halt5 2 F 8) (.tcyclerL 4 4 0) (.tcyclerL 3 4 0) (.halt5 2 F 8) (.tcyclerR 7 3 0) (.tcyclerL 1 7 0) (.tcyclerL 2 5 1) (.tcyclerL 4 4 0) (.tcyclerL 3 4 0) (.halt5 2 F 8) (.ctl 0 1 0 inv_48) (.cycler 6 2)) (.branch 2 F 4 (.tcyclerL 0 5 1) (.halt5 1 T 7) (.tcyclerL 4 1 0) (.tcyclerR 0 7 0) (.halt5 1 T 5) (.cycler 3 2) (.halt5 1 T 6) (.halt5 1 T 7) (.tcyclerL 4 1 0) (.tcyclerR 0 7 0) (.halt5 1 T 5) (.tcyclerL 3 3 0)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.branch 2 F 4 (.tcyclerR 0 7 0) (.halt5 1 T 5) (.cycler 3 2) (.tcyclerR 0 5 0) (.halt5 1 T 7) (.tcyclerR 4 1 0) (.tcyclerR 2 3 0) (.halt5 1 T 5) (.tcyclerR 3 3 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0))) (.branch 1 T 4 (.tcyclerL 2 3 0) (.tcyclerL 3 4 1) (.branch 2 T 5 (.tcyclerL 0 6 1) (.tcyclerL 3 4 1) (.halt5 2 F 6) (.tcyclerR 0 9 1) (.cycler 3 4) (.halt5 2 F 6) (.tcyclerL 3 3 1) (.tcyclerL 3 4 1) (.halt5 2 F 6) (.ctl 1 0 0 inv_49) (.tcyclerL 1 5 0) (.halt5 2 F 6)) (.tcyclerR 0 8 1) (.tcyclerR 5 3 0) (.branch 2 T 5 (.tcyclerL 2 7 1) (.tcyclerL 1 5 0) (.halt5 2 F 6) (.tcyclerR 0 6 1) (.halt5 2 F 9) (.halt5 2 F 6) (.halt5 2 F 8) (.tcyclerL 1 5 0) (.halt5 2 F 6) (.tcyclerR 2 12 1) (.tcyclerR 1 5 2) (.halt5 2 F 6)) (.tcyclerL 2 3 0) (.tcyclerL 3 4 1) (.branch 2 T 5 (.tcyclerL 0 6 1) (.tcyclerL 3 4 1) (.halt5 2 F 6) (.cycler 2 4) (.halt5 2 F 7) (.halt5 2 F 8) (.tcyclerL 3 3 1) (.tcyclerL 3 4 1) (.halt5 2 F 6) (.tcyclerL 2 5 0) (.cycler 4 2) (.halt5 2 F 8)) (.tcyclerL 2 5 1) (.ctl 0 0 0 inv_50) (.branch 2 T 5 (.tcyclerL 2 5 1) (.halt5 2 F 7) (.halt5 2 F 8) (.tcyclerR 0 6 1) (.halt5 2 F 9) (.halt5 2 F 6) (.tcyclerL 2 5 1) (.cycler 4 2) (.halt5 2 F 8) (.tcyclerL 8 7 0) (.ctl 9 9 0 inv_51) (.halt5 2 F 6))) (.branch 1 T 5 (.tcyclerL 2 4 0) (.tcyclerL 3 4 0) (.branch 2 T 6 (.tcyclerL 0 7 1) (.tcyclerL 3 4 0) (.halt5 2 F 7) (.tcyclerR 0 13 2) (.cycler 3 4) (.halt5 2 F 7) (.tcyclerL 4 3 1) (.tcyclerL 3 4 0) (.halt5 2 F 7) (.tcyclerR 5 11 1) (.tcyclerL 1 6 0) (.halt5 2 F 7)) (.tcyclerL 1 6 0) (.tcyclerR 7 3 0) (.branch 2 T 6 (.tcyclerL 0 12 1) (.tcyclerL 1 6 0) (.halt5 2 F 7) (.tcyclerR 0 12 2) (.halt5 2 F 8) (.halt5 2 F 8) (.halt5 2 F 12) (.tcyclerL 1 6 0) (.halt5 2 F 7) (.tcyclerR 5 8 0) (.halt5 2 F 8) (.halt5 2 F 8)) (.tcyclerL 2 4 0) (.tcyclerL 3 4 0) (.branch 2 T 6 (.tcyclerL 0 7 1) (.tcyclerL 3 4 0) (.halt5 2 F 7) (.tcyclerL 2 5 0) (.halt5 2 F 8) (.halt5 2 F 10) (.tcyclerL 4 3 1) (.tcyclerL 3 4 0) (.halt5 2 F 7) (.halt5 2 F 9) (.cycler 5 2) (.halt5 2 F 10)) (.cycler 5 2) (.tcyclerR 5 5 0) (.branch 2 T 6 (.tcyclerL 2 8 0) (.halt5 2 F 8) (.halt5 2 F 9) (.tcyclerL 1 12 0) (.halt5 2 F 8) (.halt5 2 F 8) (.tcyclerL 2 8 0) (.cycler 5 2) (.halt5 2 F 9) (.tcyclerR 5 8 0) (.halt5 2 F 8) (.halt5 2 F 8))) (.branch 2 F 3 (.tcyclerL 0 4 1) (.branch 1 T 6 (.tcyclerL 2 5 0) (.tcyclerL 4 4 0) (.halt5 2 T 7) (.tcyclerR 6 12 0) (.tcyclerR 11 3 0) (.tcyclerL 1 7 0) (.tcyclerL 2 5 0) (.tcyclerL 4 4 0) (.halt5 2 T 7) (.halt5 2 T 10) (.halt5 2 T 9) (.cycler 6 2)) (.tcyclerL 3 1 0) (.cycler 2 2) (.branch 1 T 4 (.tcyclerL 0 5 1) (.tcyclerL 4 4 0) (.halt5 2 T 9) (.tcyclerR 0 8 1) (.tcyclerR 5 3 0) (.halt5 2 T 5) (.tcyclerL 2 5 0) (.tcyclerL 4 4 0) (.cycler 3 2) (.halt5 2 T 6) (.halt5 2 T 8) (.halt5 2 T 5)) (.branch 2 T 4 (.tcyclerL 0 5 1) (.halt5 1 T 7) (.tcyclerR 8 1 0) (.tcyclerR 0 8 1) (.halt5 1 T 5) (.tcyclerR 6 1 0) (.halt5 1 T 6) (.halt5 1 T 7) (.cycler 3 2) (.cycler 4 2) (.halt5 1 T 5) (.tcyclerR 6 1 0)) (.branch 1 T 5 (.tcyclerL 2 4 0) (.tcyclerL 4 4 1) (.halt5 2 T 6) (.tcyclerL 2 6 0) (.tcyclerR 7 3 0) (.halt5 2 T 6) (.tcyclerL 2 4 0) (.tcyclerL 4 4 1) (.halt5 2 T 6) (.halt5 2 T 7) (.halt5 2 T 10) (.halt5 2 T 6)) (.branch 1 T 6 (.tcyclerL 2 5 0) (.tcyclerL 4 4 0) (.halt5 2 T 7) (.tcyclerL 2 8 0) (.tcyclerR 9 3 0) (.halt5 2 T 7) (.tcyclerL 2 5 0) (.tcyclerL 4 4 0) (.halt5 2 T 7) (.halt5 2 T 8) (.halt5 2 T 12) (.halt5 2 T 7)) (.tcyclerL 3 1 0) (.branch 2 T 5 (.tcyclerL 0 6 1) (.halt5 1 T 8) (.halt5 1 T 8) (.cycler 2 4) (.halt5 1 T 6) (.tcyclerR 4 7 1) (.halt5 1 T 7) (.halt5 1 T 8) (.tcyclerL 3 3 1) (.cycler 4 2) (.halt5 1 T 6) (.tcyclerR 4 7 1)) (.branch 1 T 4 (.tcyclerL 2 3 0) (.tcyclerL 4 4 0) (.halt5 2 T 5) (.tcyclerR 0 8 1) (.tcyclerR 5 3 0) (.halt5 2 T 5) (.tcyclerL 2 3 0) (.tcyclerL 4 4 0) (.halt5 2 T 5) (.halt5 2 T 6) (.halt5 2 T 8) (.halt5 2 T 5)) (.branch 2 T 4 (.tcyclerL 2 3 0) (.halt5 1 T 5) (.tcyclerR 13 1 0) (.tcyclerR 0 8 1) (.halt5 1 T 5) (.tcyclerR 6 1 0) (.tcyclerL 2 3 0) (.halt5 1 T 5) (.tcyclerL 3 3 1) (.cycler 4 2) (.halt5 1 T 5) (.tcyclerR 6 1 0))) (.tcyclerR 0 4 0) (.branch 1 T 3 (.cycler 1 4) (.tcyclerL 3 4 0) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 3 4 0) (.halt5 2 F 5) (.tcyclerR 0 5 0) (.cycler 3 4) (.halt5 2 F 5) (.tcyclerL 3 3 0) (.tcyclerL 3 4 0) (.halt5 2 F 5) (.tcyclerR 0 5 0) (.cycler 1 4) (.halt5 2 F 5)) (.tcyclerR 0 4 0) (.tcyclerR 3 3 0) (.branch 2 F 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.halt5 2 T 6) (.tcyclerR 0 5 0) (.tcyclerR 3 4 0) (.tcyclerR 4 1 0) (.tcyclerR 3 3 0) (.halt5 2 T 8) (.halt5 2 T 6) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0)) (.cycler 2 2) (.tcyclerL 3 4 0) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 3 4 0) (.halt5 2 F 5) (.tcyclerR 1 5 1) (.halt5 2 F 6) (.halt5 2 F 6) (.tcyclerL 3 3 0) (.tcyclerL 3 4 0) (.halt5 2 F 5) (.tcyclerR 1 5 1) (.cycler 3 2) (.halt5 2 F 6)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.branch 2 F 4 (.tcyclerR 1 5 1) (.cycler 3 2) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.tcyclerR 3 4 0) (.tcyclerR 4 1 0) (.tcyclerR 2 3 0) (.halt5 2 T 6) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0))) (.branch 2 T 3 (.branch 2 F 5 (.cycler 4 2) (.halt5 1 T 6) (.tcyclerL 0 7 1) (.tcyclerR 0 6 0) (.halt5 1 T 8) (.tcyclerR 5 1 0) (.cycler 2 4) (.halt5 1 T 6) (.tcyclerL 0 7 1) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.tcyclerR 5 1 0)) (.branch 1 T 4 (.tcyclerL 0 5 1) (.tcyclerL 4 4 0) (.halt5 2 F 5) (.tcyclerR 0 5 0) (.tcyclerR 4 3 0) (.halt5 2 F 5) (.tcyclerL 2 5 1) (.tcyclerL 4 4 0) (.halt5 2 F 5) (.tcyclerR 0 5 0) (.cycler 1 4) (.halt5 2 F 5)) (.branch 2 F 5 (.tcyclerL 0 6 1) (.halt5 1 T 8) (.tcyclerL 5 1 0) (.cycler 0 6) (.halt5 1 T 8) (.tcyclerR 5 1 0) (.halt5 1 T 7) (.halt5 1 T 8) (.tcyclerL 5 1 0) (.tcyclerL 3 7 0) (.tcyclerL 1 5 0) (.tcyclerR 5 1 0)) (.tcyclerR 0 4 0) (.branch 1 T 6 (.halt5 2 F 8) (.tcyclerL 7 4 0) (.cycler 3 4) (.tcyclerR 0 7 0) (.tcyclerR 4 3 1) (.halt5 2 F 7) (.tcyclerR 2 5 0) (.tcyclerL 7 4 0) (.halt5 2 F 9) (.tcyclerR 0 7 0) (.tcyclerR 1 6 1) (.halt5 2 F 7)) (.branch 2 F 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 7 1 0) (.tcyclerR 0 5 0) (.halt5 1 T 7) (.tcyclerR 4 1 0) (.halt5 1 T 6) (.halt5 1 T 12) (.tcyclerL 9 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0)) (.cycler 2 2) (.branch 1 T 4 (.tcyclerL 0 5 1) (.tcyclerL 4 4 0) (.halt5 2 F 5) (.halt5 2 F 6) (.tcyclerR 5 3 0) (.tcyclerL 1 9 0) (.tcyclerL 2 5 1) (.tcyclerL 4 4 0) (.halt5 2 F 5) (.halt5 2 F 6) (.tcyclerR 1 5 1) (.cycler 3 2)) (.branch 2 F 5 (.tcyclerL 0 6 1) (.halt5 1 T 8) (.tcyclerL 5 1 0) (.cycler 2 4) (.halt5 1 T 6) (.cycler 4 2) (.halt5 1 T 7) (.halt5 1 T 8) (.tcyclerL 5 1 0) (.tcyclerL 3 5 0) (.halt5 1 T 6) (.tcyclerL 3 3 0)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.branch 2 F 4 (.cycler 4 2) (.halt5 1 T 5) (.cycler 3 2) (.tcyclerR 0 5 0) (.halt5 1 T 7) (.tcyclerR 4 1 0) (.tcyclerR 2 3 0) (.halt5 1 T 5) (.tcyclerR 3 3 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0))))
private lemma cert_ok_1_6 : checkTree (initPTM2 true ⟨true, .left, 0⟩) cert_1_6 = true := by rfl
private def cert_1_7 : ProofTree := (.branch 1 T 2 (.tcyclerL 0 3 1) (.tcyclerL 3 1 0) (.branch 2 F 3 (.tcyclerL 0 4 1) (.tcyclerL 4 1 0) (.tcyclerL 3 1 0) (.branch 2 T 6 (.tcyclerL 0 7 1) (.tcyclerL 7 1 0) (.cycler 0 8) (.tcyclerR 0 7 1) (.tcyclerL 7 1 0) (.tcyclerR 0 8 1) (.tcyclerL 4 3 1) (.tcyclerL 7 1 0) (.halt5 0 T 8) (.tcyclerR 4 7 0) (.cycler 1 6) (.tcyclerR 0 8 1)) (.tcyclerL 4 1 0) (.branch 2 T 5 (.cycler 0 6) (.tcyclerL 6 1 0) (.tcyclerR 6 1 0) (.tcyclerR 0 6 1) (.tcyclerL 6 1 0) (.tcyclerR 6 1 0) (.tcyclerL 5 3 0) (.tcyclerL 6 1 0) (.cycler 4 2) (.tcyclerR 5 7 0) (.tcyclerR 1 5 2) (.tcyclerR 6 1 0)) (.branch 2 T 6 (.tcyclerL 0 7 1) (.tcyclerL 7 1 0) (.tcyclerL 3 4 0) (.tcyclerL 0 7 1) (.tcyclerL 7 1 0) (.cycler 3 4) (.tcyclerL 4 3 1) (.tcyclerL 7 1 0) (.tcyclerL 3 4 0) (.tcyclerR 12 7 1) (.tcyclerL 1 6 0) (.halt5 0 T 8)) (.tcyclerL 4 1 0) (.tcyclerL 3 1 0) (.branch 2 T 6 (.halt5 0 T 7) (.tcyclerL 13 1 0) (.tcyclerL 7 5 1) (.tcyclerR 0 7 1) (.tcyclerL 1 7 0) (.halt5 0 T 13) (.halt5 0 T 7) (.tcyclerL 2 5 1) (.halt5 0 T 9) (.tcyclerR 4 7 0) (.tcyclerL 1 9 0) (.halt5 0 T 13)) (.tcyclerL 1 3 0) (.branch 2 T 5 (.halt5 0 T 6) (.tcyclerL 8 1 0) (.tcyclerR 8 1 0) (.tcyclerR 0 6 1) (.tcyclerL 10 1 0) (.tcyclerR 6 1 0) (.halt5 0 T 6) (.tcyclerL 8 1 0) (.tcyclerL 6 3 0) (.tcyclerR 5 7 0) (.tcyclerL 5 13 1) (.tcyclerR 6 1 0))) (.branch 0 T 3 (.cycler 0 4) (.tcyclerL 4 1 0) (.branch 2 F 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.tcyclerL 5 1 0) (.tcyclerR 4 1 0) (.tcyclerR 0 7 1) (.tcyclerL 5 1 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerR 4 1 0)) (.tcyclerR 0 4 0) (.tcyclerL 4 1 0) (.branch 2 F 4 (.tcyclerR 0 5 0) (.tcyclerL 5 1 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.tcyclerL 5 1 0) (.tcyclerR 4 1 0) (.tcyclerR 0 7 0) (.tcyclerL 5 1 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0)) (.tcyclerR 0 6 0) (.tcyclerL 4 1 0) (.branch 2 F 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.tcyclerL 4 1 0) (.cycler 3 2) (.tcyclerR 0 6 0) (.halt5 2 T 5) (.tcyclerL 3 6 0) (.tcyclerL 5 1 0) (.tcyclerL 4 1 0) (.halt5 2 T 6) (.tcyclerR 0 6 0) (.halt5 2 T 5)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.branch 2 F 4 (.cycler 3 2) (.tcyclerR 0 6 0) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.halt5 2 T 9) (.tcyclerR 4 1 0) (.halt5 2 T 6) (.tcyclerR 2 3 0) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0))) (.tcyclerL 4 1 0) (.branch 2 T 3 (.cycler 0 4) (.tcyclerL 4 1 0) (.branch 2 F 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.tcyclerL 5 1 0) (.tcyclerR 4 1 0) (.tcyclerR 4 3 1) (.tcyclerL 5 1 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerR 4 1 0)) (.tcyclerR 0 4 0) (.tcyclerL 4 1 0) (.branch 2 F 4 (.tcyclerR 0 5 0) (.tcyclerL 5 1 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.tcyclerL 5 1 0) (.tcyclerR 4 1 0) (.tcyclerR 4 3 1) (.tcyclerL 5 1 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0)) (.branch 2 F 6 (.tcyclerR 0 7 0) (.cycler 1 6) (.tcyclerL 3 5 1) (.tcyclerR 0 7 0) (.tcyclerR 2 14 0) (.tcyclerR 6 1 0) (.tcyclerR 4 3 0) (.tcyclerR 2 9 0) (.halt5 0 T 20) (.tcyclerR 0 7 0) (.tcyclerR 1 6 1) (.tcyclerR 6 1 0)) (.tcyclerL 4 1 0) (.branch 2 F 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.tcyclerL 4 1 0) (.halt5 0 T 5) (.tcyclerL 7 1 0) (.cycler 3 2) (.halt5 0 T 9) (.tcyclerL 5 1 0) (.tcyclerL 4 1 0) (.halt5 0 T 5) (.tcyclerR 1 6 1) (.tcyclerL 3 3 0)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.branch 2 F 4 (.halt5 0 T 5) (.tcyclerL 7 1 0) (.cycler 3 2) (.tcyclerR 0 5 0) (.tcyclerR 3 6 0) (.tcyclerR 4 1 0) (.halt5 0 T 5) (.tcyclerR 2 3 0) (.tcyclerR 3 3 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0))) (.branch 0 T 5 (.tcyclerL 0 6 1) (.tcyclerL 6 1 0) (.branch 2 F 6 (.tcyclerL 0 7 1) (.tcyclerL 7 1 0) (.tcyclerL 6 1 0) (.cycler 3 4) (.tcyclerL 7 1 0) (.halt5 2 T 8) (.tcyclerL 3 4 1) (.tcyclerL 7 1 0) (.tcyclerL 6 1 0) (.halt5 2 T 10) (.tcyclerL 1 6 0) (.halt5 2 T 8)) (.tcyclerR 0 8 1) (.cycler 2 4) (.branch 2 T 6 (.tcyclerL 0 7 1) (.tcyclerL 7 1 0) (.halt5 2 F 7) (.halt5 2 F 8) (.tcyclerL 12 1 0) (.halt5 2 F 8) (.cycler 3 4) (.tcyclerL 7 1 0) (.halt5 2 F 7) (.halt5 2 F 8) (.tcyclerR 1 9 2) (.halt5 2 F 8)) (.tcyclerL 3 3 1) (.tcyclerL 6 1 0) (.branch 2 F 6 (.tcyclerL 0 7 1) (.tcyclerL 7 1 0) (.tcyclerL 6 1 0) (.cycler 5 2) (.tcyclerL 2 5 0) (.halt5 2 T 7) (.tcyclerL 3 4 1) (.tcyclerL 7 1 0) (.tcyclerL 6 1 0) (.halt5 2 T 8) (.tcyclerL 4 3 0) (.halt5 2 T 7)) (.tcyclerR 4 6 1) (.cycler 4 2) (.branch 2 T 6 (.halt5 2 F 8) (.tcyclerL 2 5 0) (.halt5 2 F 8) (.halt5 2 F 8) (.tcyclerR 2 15 1) (.halt5 2 F 8) (.cycler 5 2) (.tcyclerL 2 5 0) (.halt5 2 F 8) (.halt5 2 F 8) (.tcyclerR 4 7 1) (.halt5 2 F 8))) (.tcyclerL 3 1 0) (.branch 2 F 3 (.tcyclerL 0 4 1) (.tcyclerL 4 1 0) (.tcyclerL 3 1 0) (.branch 0 T 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.halt5 2 T 8) (.tcyclerR 0 6 1) (.tcyclerL 8 1 0) (.halt5 2 T 5) (.halt5 2 T 7) (.tcyclerL 5 1 0) (.cycler 3 2) (.halt5 2 T 9) (.halt5 2 T 6) (.halt5 2 T 5)) (.cycler 2 2) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.tcyclerR 8 1 0) (.halt5 0 T 5) (.tcyclerL 8 1 0) (.tcyclerR 6 1 0) (.tcyclerL 4 3 0) (.tcyclerL 5 1 0) (.cycler 3 2) (.halt5 0 T 5) (.cycler 4 2) (.tcyclerR 6 1 0)) (.branch 2 T 6 (.tcyclerL 0 7 1) (.tcyclerL 7 1 0) (.tcyclerL 3 4 0) (.halt5 0 T 7) (.tcyclerL 2 5 0) (.tcyclerR 8 5 0) (.tcyclerL 4 3 1) (.tcyclerL 7 1 0) (.tcyclerL 3 4 0) (.halt5 0 T 7) (.cycler 5 2) (.halt5 0 T 11)) (.tcyclerL 4 1 0) (.tcyclerL 3 1 0) (.branch 0 T 4 (.tcyclerL 0 6 1) (.tcyclerL 2 3 0) (.halt5 2 T 5) (.tcyclerR 0 6 1) (.halt5 2 T 11) (.halt5 2 T 5) (.halt5 2 T 8) (.tcyclerL 2 3 0) (.halt5 2 T 5) (.halt5 2 T 9) (.halt5 2 T 6) (.halt5 2 T 5)) (.branch 2 T 5 (.tcyclerL 0 6 1) (.tcyclerL 6 1 0) (.tcyclerL 1 6 0) (.halt5 0 T 6) (.cycler 2 4) (.tcyclerR 1 8 2) (.tcyclerL 4 3 0) (.tcyclerL 6 1 0) (.tcyclerL 3 3 1) (.halt5 0 T 6) (.cycler 4 2) (.tcyclerR 4 6 1)) (.branch 2 T 4 (.halt5 0 T 5) (.tcyclerL 2 3 0) (.tcyclerR 13 1 0) (.halt5 0 T 5) (.tcyclerR 2 13 1) (.tcyclerR 6 1 0) (.halt5 0 T 5) (.tcyclerL 2 3 0) (.tcyclerL 3 3 1) (.halt5 0 T 5) (.cycler 4 2) (.tcyclerR 6 1 0))) (.branch 0 T 3 (.tcyclerL 0 5 1) (.tcyclerR 0 5 0) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.halt5 2 F 5) (.tcyclerR 0 5 0) (.tcyclerL 5 1 0) (.halt5 2 F 5) (.ctl 9 12 0 inv_52) (.tcyclerL 5 1 0) (.halt5 2 F 5) (.tcyclerR 0 5 0) (.cycler 1 4) (.halt5 2 F 5)) (.tcyclerR 0 4 0) (.tcyclerR 0 9 0) (.branch 2 F 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.halt5 2 T 6) (.tcyclerR 0 5 0) (.halt5 2 T 10) (.tcyclerR 4 1 0) (.tcyclerR 0 7 0) (.halt5 2 T 8) (.halt5 2 T 6) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0)) (.tcyclerL 3 5 0) (.cycler 2 2) (.branch 2 T 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.halt5 2 F 5) (.halt5 2 F 6) (.tcyclerR 0 6 0) (.halt5 2 F 6) (.halt5 2 F 10) (.tcyclerL 5 1 0) (.halt5 2 F 5) (.cycler 3 2) (.tcyclerR 0 6 0) (.halt5 2 F 6)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.branch 2 F 4 (.cycler 3 2) (.tcyclerR 0 6 0) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.halt5 2 T 9) (.tcyclerR 4 1 0) (.halt5 2 T 6) (.tcyclerR 2 3 0) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0))) (.tcyclerR 1 3 1) (.branch 2 T 3 (.branch 0 T 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.halt5 2 F 5) (.tcyclerR 0 5 0) (.tcyclerL 5 1 0) (.halt5 2 F 5) (.halt5 2 F 7) (.tcyclerL 5 1 0) (.halt5 2 F 5) (.tcyclerR 0 5 0) (.cycler 1 4) (.halt5 2 F 5)) (.branch 2 F 5 (.halt5 0 T 6) (.cycler 4 2) (.tcyclerL 7 1 0) (.tcyclerR 0 6 0) (.tcyclerR 4 8 0) (.tcyclerR 5 1 0) (.halt5 0 T 6) (.cycler 2 4) (.tcyclerL 7 1 0) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.tcyclerR 5 1 0)) (.branch 2 F 5 (.tcyclerL 0 6 1) (.tcyclerL 6 1 0) (.tcyclerL 5 1 0) (.cycler 0 6) (.tcyclerL 6 1 0) (.tcyclerR 5 1 0) (.halt5 0 T 9) (.tcyclerL 6 1 0) (.tcyclerL 5 1 0) (.tcyclerL 3 7 0) (.tcyclerL 1 5 0) (.tcyclerR 5 1 0)) (.tcyclerR 0 4 0) (.branch 2 F 9 (.halt5 0 T 10) (.cycler 8 2) (.tcyclerR 2 14 0) (.tcyclerR 0 10 0) (.tcyclerR 4 6 2) (.tcyclerR 9 1 0) (.halt5 0 T 10) (.tcyclerR 2 8 0) (.tcyclerR 7 3 0) (.tcyclerR 0 10 0) (.tcyclerR 1 9 1) (.tcyclerR 9 1 0)) (.branch 2 F 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 7 1 0) (.tcyclerR 0 5 0) (.ctl 0 0 0 inv_53) (.tcyclerR 4 1 0) (.halt5 0 T 8) (.ctl 0 0 0 inv_54) (.tcyclerL 9 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0)) (.branch 0 T 4 (.tcyclerL 0 5 1) (.tcyclerL 5 1 0) (.halt5 2 F 5) (.tcyclerR 0 6 0) (.halt5 2 F 6) (.halt5 2 F 8) (.tcyclerL 4 5 1) (.tcyclerL 5 1 0) (.halt5 2 F 5) (.tcyclerR 0 6 0) (.halt5 2 F 6) (.cycler 3 2)) (.cycler 2 2) (.branch 2 F 5 (.tcyclerL 0 6 1) (.tcyclerL 6 1 0) (.tcyclerL 5 1 0) (.halt5 0 T 6) (.cycler 2 4) (.cycler 4 2) (.tcyclerL 3 6 0) (.tcyclerL 6 1 0) (.tcyclerL 5 1 0) (.halt5 0 T 6) (.tcyclerL 3 5 0) (.tcyclerL 3 3 0)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.branch 2 F 4 (.halt5 0 T 5) (.cycler 4 2) (.cycler 3 2) (.tcyclerR 0 5 0) (.tcyclerR 3 6 0) (.tcyclerR 4 1 0) (.halt5 0 T 5) (.tcyclerR 2 3 0) (.tcyclerR 3 3 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0))))
private lemma cert_ok_1_7 : checkTree (initPTM2 true ⟨true, .left, 1⟩) cert_1_7 = true := by rfl
private def cert_1_8 : ProofTree := (.branch 2 T 2 (.tcyclerL 0 3 1) (.branch 2 F 4 (.tcyclerL 0 5 1) (.tcyclerL 3 2 0) (.tcyclerL 4 1 0) (.branch 0 T 5 (.tcyclerL 0 6 1) (.tcyclerL 3 3 0) (.tcyclerL 0 7 1) (.halt5 1 T 7) (.halt5 1 T 9) (.tcyclerR 0 9 2) (.halt5 1 T 7) (.tcyclerL 3 3 0) (.cycler 4 2) (.halt5 1 T 7) (.tcyclerL 1 5 0) (.ctl 4 4 0 inv_55)) (.branch 1 T 5 (.tcyclerL 0 6 1) (.tcyclerL 3 3 0) (.cycler 3 4) (.ctl 0 4 0 inv_56) (.tcyclerR 9 3 0) (.tcyclerR 6 4 0) (.halt5 0 T 8) (.tcyclerL 3 3 0) (.cycler 4 2) (.tcyclerR 5 6 0) (.tcyclerL 1 5 0) (.tcyclerR 6 4 0)) (.tcyclerL 2 3 0) (.branch 1 T 6 (.halt5 0 T 7) (.tcyclerL 3 5 0) (.tcyclerL 2 5 0) (.halt5 0 T 7) (.tcyclerR 12 5 0) (.tcyclerL 1 7 0) (.halt5 0 T 7) (.tcyclerL 3 5 0) (.tcyclerL 2 5 0) (.halt5 0 T 7) (.tcyclerL 1 13 0) (.halt5 0 T 10)) (.tcyclerL 3 2 0) (.tcyclerL 4 1 0) (.branch 0 T 5 (.tcyclerL 0 7 1) (.halt5 1 T 6) (.tcyclerL 2 4 0) (.halt5 1 T 7) (.halt5 1 T 9) (.halt5 1 T 12) (.halt5 1 T 8) (.halt5 1 T 6) (.tcyclerL 2 4 0) (.halt5 1 T 7) (.halt5 1 T 8) (.halt5 1 T 12)) (.branch 1 T 5 (.halt5 0 T 6) (.tcyclerL 3 4 0) (.tcyclerL 2 4 0) (.ctl 0 4 0 inv_57) (.tcyclerR 9 3 0) (.ctl 0 0 0 inv_12) (.halt5 0 T 6) (.tcyclerL 3 4 0) (.tcyclerL 2 4 0) (.tcyclerR 5 6 0) (.tcyclerL 1 8 0) (.tcyclerR 5 6 0)) (.branch 1 T 6 (.tcyclerL 0 7 1) (.tcyclerL 3 4 0) (.tcyclerR 20 1 0) (.tcyclerL 0 7 1) (.cycler 3 4) (.tcyclerR 11 1 0) (.halt5 0 T 9) (.tcyclerL 3 4 0) (.tcyclerL 4 3 1) (.halt5 0 T 13) (.tcyclerL 1 6 0) (.tcyclerR 11 1 0))) (.branch 2 F 3 (.tcyclerL 0 4 1) (.tcyclerL 3 2 0) (.tcyclerL 3 1 0) (.branch 1 T 5 (.halt5 0 T 6) (.halt5 0 T 9) (.cycler 0 8) (.tcyclerR 0 6 1) (.halt5 0 T 8) (.tcyclerR 0 7 1) (.halt5 0 T 6) (.halt5 0 T 9) (.cycler 2 4) (.ctl 9 11 0 inv_58) (.ctl 1 2 0 inv_59) (.tcyclerR 0 7 1)) (.branch 1 T 6 (.tcyclerL 0 7 1) (.tcyclerL 4 3 0) (.cycler 3 4) (.halt5 0 T 7) (.tcyclerR 7 3 0) (.tcyclerR 8 4 0) (.halt5 0 T 9) (.tcyclerL 4 3 0) (.cycler 5 2) (.halt5 0 T 7) (.ctl 0 0 0 inv_60) (.tcyclerR 9 4 0)) (.tcyclerR 6 1 0) (.branch 1 T 5 (.halt5 0 T 6) (.tcyclerL 3 5 0) (.tcyclerL 2 4 0) (.halt5 0 T 12) (.halt5 0 T 8) (.halt5 0 T 11) (.halt5 0 T 6) (.tcyclerL 3 5 0) (.tcyclerL 2 4 0) (.tcyclerL 12 8 0) (.tcyclerL 2 6 0) (.halt5 0 T 7)) (.tcyclerL 3 2 0) (.tcyclerL 3 1 0) (.branch 1 T 5 (.halt5 0 T 6) (.halt5 0 T 10) (.tcyclerL 6 5 0) (.tcyclerR 0 6 1) (.halt5 0 T 8) (.tcyclerL 16 5 0) (.halt5 0 T 6) (.halt5 0 T 10) (.tcyclerL 6 5 0) (.tcyclerL 10 5 0) (.tcyclerL 8 5 0) (.tcyclerL 12 5 0)) (.tcyclerL 1 3 0) (.tcyclerR 8 1 0)) (.branch 0 T 3 (.cycler 0 4) (.branch 2 F 5 (.tcyclerL 0 6 1) (.tcyclerL 4 2 0) (.tcyclerL 5 1 0) (.tcyclerL 3 3 0) (.halt5 1 T 6) (.tcyclerR 0 7 1) (.halt5 1 T 7) (.tcyclerL 4 2 0) (.tcyclerL 5 1 0) (.halt5 1 T 7) (.halt5 1 T 6) (.tcyclerR 0 7 1)) (.branch 2 F 4 (.tcyclerL 0 5 1) (.tcyclerL 4 2 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.halt5 1 T 7) (.tcyclerR 4 1 0) (.halt5 1 T 6) (.tcyclerL 4 2 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerR 4 1 0)) (.tcyclerR 0 4 0) (.branch 2 F 5 (.halt5 1 T 10) (.tcyclerL 4 2 0) (.tcyclerL 5 1 0) (.tcyclerR 3 3 0) (.halt5 1 T 6) (.tcyclerR 0 7 0) (.halt5 1 T 7) (.tcyclerL 4 2 0) (.tcyclerL 5 1 0) (.tcyclerR 3 3 0) (.halt5 1 T 6) (.tcyclerR 0 7 0)) (.branch 2 F 4 (.tcyclerR 0 5 0) (.tcyclerL 4 2 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.halt5 1 T 7) (.tcyclerR 4 1 0) (.halt5 1 T 6) (.tcyclerL 4 2 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0)) (.branch 1 T 5 (.tcyclerL 3 3 0) (.halt5 2 F 8) (.tcyclerR 0 7 0) (.tcyclerR 0 6 0) (.halt5 2 F 7) (.halt5 2 F 6) (.tcyclerL 3 3 0) (.halt5 2 F 8) (.cycler 2 4) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.halt5 2 F 6)) (.branch 2 F 5 (.tcyclerL 0 6 1) (.tcyclerL 4 2 0) (.tcyclerL 5 1 0) (.tcyclerL 3 3 0) (.halt5 1 T 6) (.cycler 2 4) (.halt5 1 T 7) (.tcyclerL 4 2 0) (.tcyclerL 5 1 0) (.halt5 1 T 7) (.halt5 1 T 6) (.tcyclerL 1 7 0)) (.branch 2 F 4 (.tcyclerL 0 5 1) (.tcyclerL 4 2 0) (.tcyclerL 4 1 0) (.cycler 3 2) (.halt5 1 T 5) (.tcyclerR 0 6 0) (.halt5 1 T 6) (.tcyclerL 4 2 0) (.tcyclerL 4 1 0) (.cycler 2 4) (.halt5 1 T 5) (.tcyclerR 0 6 0)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.branch 2 F 4 (.cycler 3 2) (.halt5 1 T 5) (.tcyclerR 0 6 0) (.tcyclerR 0 5 0) (.halt5 1 T 7) (.tcyclerR 4 1 0) (.tcyclerR 0 7 0) (.halt5 1 T 5) (.tcyclerR 2 3 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0))) (.branch 1 T 3 (.cycler 0 4) (.branch 2 F 5 (.tcyclerL 0 6 1) (.tcyclerL 4 2 0) (.tcyclerL 5 1 0) (.halt5 0 T 6) (.tcyclerL 3 3 0) (.tcyclerR 4 3 1) (.tcyclerL 3 5 0) (.tcyclerL 4 2 0) (.tcyclerL 5 1 0) (.halt5 0 T 6) (.tcyclerL 3 4 0) (.tcyclerR 4 3 1)) (.branch 2 F 4 (.tcyclerL 0 5 1) (.tcyclerL 4 2 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.cycler 3 4) (.tcyclerR 4 1 0) (.tcyclerL 4 5 0) (.tcyclerL 4 2 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerR 4 1 0)) (.tcyclerR 0 4 0) (.branch 2 F 5 (.tcyclerR 3 7 1) (.tcyclerL 4 2 0) (.tcyclerL 5 1 0) (.halt5 0 T 6) (.tcyclerR 3 3 0) (.tcyclerR 4 3 1) (.tcyclerR 3 5 1) (.tcyclerL 4 2 0) (.tcyclerL 5 1 0) (.halt5 0 T 6) (.tcyclerR 3 3 0) (.tcyclerR 4 3 1)) (.branch 2 F 4 (.tcyclerR 0 5 0) (.tcyclerL 4 2 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.tcyclerR 3 4 0) (.tcyclerR 4 1 0) (.tcyclerR 3 3 0) (.tcyclerL 4 2 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0)) (.branch 0 T 6 (.tcyclerL 0 7 1) (.halt5 2 F 8) (.halt5 2 F 7) (.tcyclerR 0 8 0) (.cycler 3 4) (.halt5 2 F 9) (.tcyclerL 4 3 1) (.halt5 2 F 8) (.halt5 2 F 7) (.tcyclerR 0 8 0) (.cycler 5 2) (.halt5 2 F 9)) (.branch 2 F 5 (.tcyclerL 0 6 1) (.tcyclerL 4 2 0) (.tcyclerL 5 1 0) (.halt5 0 T 6) (.tcyclerL 3 3 0) (.cycler 2 4) (.tcyclerL 3 5 0) (.tcyclerL 4 2 0) (.tcyclerL 5 1 0) (.halt5 0 T 6) (.tcyclerL 3 4 0) (.tcyclerL 1 7 0)) (.branch 2 F 4 (.tcyclerL 0 5 1) (.tcyclerL 4 2 0) (.tcyclerL 4 1 0) (.halt5 0 T 5) (.cycler 3 2) (.tcyclerR 4 3 0) (.tcyclerL 2 5 1) (.tcyclerL 4 2 0) (.tcyclerL 4 1 0) (.halt5 0 T 5) (.cycler 2 4) (.tcyclerR 4 3 0)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.branch 2 F 4 (.halt5 0 T 5) (.cycler 3 2) (.tcyclerL 7 1 0) (.tcyclerR 0 5 0) (.tcyclerR 3 4 0) (.tcyclerR 4 1 0) (.halt5 0 T 5) (.tcyclerR 2 8 0) (.tcyclerR 2 3 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0))) (.branch 2 F 4 (.tcyclerR 0 5 0) (.tcyclerL 4 2 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.branch 1 T 7 (.tcyclerR 0 8 0) (.tcyclerL 5 3 0) (.cycler 4 4) (.tcyclerR 0 8 0) (.tcyclerR 5 3 1) (.tcyclerR 4 4 0) (.halt5 0 T 10) (.tcyclerL 5 3 0) (.cycler 6 2) (.tcyclerR 0 8 0) (.tcyclerR 1 7 1) (.tcyclerR 4 4 0)) (.tcyclerR 4 1 0) (.branch 1 T 6 (.halt5 0 T 7) (.tcyclerL 4 5 0) (.cycler 3 4) (.tcyclerR 0 7 0) (.halt5 0 T 9) (.tcyclerR 4 3 1) (.halt5 0 T 7) (.tcyclerL 4 5 0) (.tcyclerR 2 5 0) (.tcyclerR 0 7 0) (.tcyclerR 1 6 1) (.halt5 0 T 8)) (.tcyclerL 4 2 0) (.tcyclerL 4 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0)) (.branch 1 T 4 (.branch 0 T 5 (.tcyclerL 0 6 1) (.halt5 2 F 7) (.halt5 2 F 6) (.tcyclerR 0 9 1) (.halt5 2 F 7) (.halt5 2 F 6) (.tcyclerL 3 3 1) (.halt5 2 F 7) (.halt5 2 F 6) (.tcyclerR 8 6 0) (.tcyclerL 1 5 0) (.halt5 2 F 6)) (.branch 2 F 7 (.tcyclerL 0 8 1) (.tcyclerL 6 2 0) (.tcyclerL 7 1 0) (.halt5 0 T 8) (.tcyclerL 5 3 0) (.tcyclerL 2 6 0) (.tcyclerL 3 5 1) (.tcyclerL 6 2 0) (.tcyclerL 7 1 0) (.halt5 0 T 8) (.tcyclerL 4 4 0) (.halt5 0 T 9)) (.tcyclerL 2 3 0) (.branch 0 T 5 (.tcyclerL 0 10 1) (.tcyclerL 1 5 0) (.halt5 2 F 6) (.tcyclerR 0 6 1) (.halt5 2 F 7) (.halt5 2 F 6) (.tcyclerR 0 8 1) (.tcyclerL 1 5 0) (.halt5 2 F 6) (.tcyclerR 5 6 0) (.tcyclerR 1 5 2) (.halt5 2 F 6)) (.branch 2 F 7 (.halt5 0 T 11) (.tcyclerL 1 7 1) (.tcyclerL 8 5 0) (.halt5 0 T 8) (.tcyclerR 5 3 0) (.tcyclerR 5 5 0) (.tcyclerR 3 5 0) (.ctl 6 0 0 inv_61) (.ctl 6 0 0 inv_62) (.halt5 0 T 8) (.tcyclerR 5 3 0) (.halt5 0 T 9)) (.branch 2 F 8 (.halt5 0 T 12) (.halt5 0 T 11) (.halt5 0 T 11) (.tcyclerR 0 9 1) (.tcyclerR 7 4 0) (.tcyclerR 8 1 0) (.tcyclerR 6 3 0) (.halt5 0 T 11) (.halt5 0 T 11) (.halt5 0 T 12) (.tcyclerR 1 8 2) (.tcyclerR 8 1 0)) (.branch 0 T 5 (.tcyclerL 0 6 1) (.halt5 2 F 7) (.halt5 2 F 6) (.tcyclerR 0 8 1) (.cycler 3 4) (.cycler 2 4) (.tcyclerL 3 3 1) (.halt5 2 F 7) (.halt5 2 F 6) (.tcyclerR 5 6 0) (.cycler 4 2) (.cycler 5 2)) (.branch 2 F 7 (.tcyclerL 0 8 1) (.tcyclerL 6 2 0) (.tcyclerL 7 1 0) (.halt5 0 T 8) (.tcyclerL 5 3 0) (.tcyclerL 2 6 0) (.tcyclerL 3 5 1) (.tcyclerL 6 2 0) (.tcyclerL 7 1 0) (.halt5 0 T 8) (.tcyclerL 4 4 0) (.halt5 0 T 9)) (.tcyclerL 2 3 0) (.branch 0 T 5 (.tcyclerL 0 8 1) (.tcyclerR 3 9 0) (.halt5 2 F 8) (.tcyclerR 0 6 1) (.halt5 2 F 7) (.halt5 2 F 6) (.tcyclerL 3 5 2) (.cycler 4 2) (.halt5 2 F 8) (.tcyclerR 5 6 0) (.tcyclerR 4 5 0) (.halt5 2 F 6)) (.branch 0 T 8 (.tcyclerL 0 10 2) (.ctl 9 10 0 inv_63) (.halt5 2 F 15) (.tcyclerR 0 11 1) (.tcyclerR 4 5 0) (.tcyclerR 2 7 1) (.ctl 1 0 0 inv_64) (.tcyclerR 4 7 1) (.ctl 9 9 0 inv_65) (.tcyclerR 6 6 2) (.tcyclerR 4 5 0) (.cycler 7 2)) (.branch 0 T 6 (.tcyclerL 0 8 1) (.halt5 2 F 8) (.halt5 2 F 10) (.tcyclerR 0 8 1) (.halt5 2 F 8) (.halt5 2 F 10) (.tcyclerL 3 5 2) (.halt5 2 F 11) (.tcyclerL 2 5 1) (.tcyclerR 6 6 0) (.halt5 2 F 8) (.cycler 5 2))) (.branch 2 F 4 (.tcyclerL 0 5 1) (.tcyclerL 3 2 0) (.tcyclerL 4 1 0) (.branch 0 T 5 (.tcyclerL 0 6 1) (.tcyclerL 3 3 0) (.halt5 1 T 8) (.tcyclerR 0 8 2) (.halt5 1 T 6) (.cycler 2 4) (.halt5 1 T 7) (.tcyclerL 3 3 0) (.cycler 4 2) (.halt5 1 T 11) (.halt5 1 T 6) (.halt5 1 T 7)) (.branch 1 T 5 (.tcyclerL 0 6 1) (.tcyclerL 3 3 0) (.cycler 3 4) (.halt5 0 T 6) (.tcyclerR 7 3 0) (.cycler 2 4) (.halt5 0 T 8) (.tcyclerL 3 3 0) (.cycler 4 2) (.halt5 0 T 6) (.tcyclerR 5 5 0) (.cycler 5 2)) (.tcyclerL 2 3 0) (.branch 1 T 6 (.halt5 0 T 7) (.tcyclerL 3 5 0) (.tcyclerL 2 5 0) (.halt5 0 T 7) (.tcyclerR 8 5 0) (.tcyclerL 1 7 0) (.halt5 0 T 7) (.tcyclerL 3 5 0) (.tcyclerL 2 5 0) (.halt5 0 T 7) (.tcyclerR 7 5 0) (.cycler 6 2)) (.tcyclerL 3 2 0) (.tcyclerL 4 1 0) (.branch 0 T 5 (.tcyclerL 0 7 1) (.halt5 1 T 6) (.tcyclerL 2 4 0) (.tcyclerR 0 8 2) (.halt5 1 T 6) (.tcyclerL 1 6 0) (.halt5 1 T 8) (.halt5 1 T 6) (.tcyclerL 2 4 0) (.halt5 1 T 11) (.halt5 1 T 6) (.halt5 1 T 7)) (.branch 1 T 5 (.halt5 0 T 6) (.tcyclerL 3 4 0) (.tcyclerL 2 4 0) (.halt5 0 T 6) (.tcyclerR 7 3 0) (.tcyclerL 1 6 0) (.halt5 0 T 6) (.tcyclerL 3 4 0) (.tcyclerL 2 4 0) (.halt5 0 T 6) (.tcyclerR 5 5 0) (.cycler 5 2)) (.branch 1 T 6 (.tcyclerL 0 7 1) (.tcyclerL 3 4 0) (.tcyclerL 2 9 0) (.halt5 0 T 7) (.tcyclerR 8 5 0) (.tcyclerL 2 5 0) (.halt5 0 T 9) (.tcyclerL 3 4 0) (.tcyclerL 4 3 1) (.halt5 0 T 7) (.tcyclerR 7 5 0) (.cycler 5 2))) (.branch 2 F 3 (.tcyclerL 0 4 1) (.tcyclerL 3 2 0) (.tcyclerL 3 1 0) (.branch 0 T 4 (.tcyclerL 0 5 1) (.tcyclerL 3 3 1) (.halt5 1 T 7) (.tcyclerR 0 6 1) (.halt5 1 T 5) (.tcyclerR 0 9 1) (.halt5 1 T 6) (.tcyclerL 3 3 1) (.cycler 3 2) (.ctl 0 1 0 inv_66) (.halt5 1 T 5) (.cycler 2 4)) (.branch 1 T 4 (.tcyclerL 0 5 1) (.tcyclerL 3 3 1) (.cycler 3 4) (.halt5 0 T 5) (.tcyclerR 5 3 0) (.tcyclerR 6 4 0) (.halt5 0 T 7) (.tcyclerL 3 3 1) (.cycler 3 2) (.halt5 0 T 5) (.ctl 0 0 0 inv_60) (.cycler 2 4)) (.cycler 2 2) (.branch 1 T 5 (.halt5 0 T 6) (.tcyclerL 3 5 0) (.tcyclerL 2 4 0) (.halt5 0 T 6) (.tcyclerR 6 5 0) (.halt5 0 T 8) (.halt5 0 T 6) (.tcyclerL 3 5 0) (.tcyclerL 2 4 0) (.halt5 0 T 6) (.ctl 1 0 0 inv_67) (.tcyclerL 2 6 0)) (.tcyclerL 3 2 0) (.tcyclerL 3 1 0) (.branch 0 T 4 (.tcyclerL 0 6 1) (.halt5 1 T 5) (.tcyclerL 2 3 0) (.tcyclerR 0 6 1) (.halt5 1 T 5) (.tcyclerR 2 13 1) (.halt5 1 T 7) (.halt5 1 T 5) (.tcyclerL 2 3 0) (.ctl 0 1 0 inv_68) (.halt5 1 T 5) (.tcyclerL 2 5 1)) (.branch 1 T 4 (.halt5 0 T 5) (.tcyclerL 3 4 1) (.tcyclerL 2 3 0) (.halt5 0 T 5) (.tcyclerR 5 3 0) (.tcyclerR 1 8 2) (.halt5 0 T 5) (.tcyclerL 3 4 1) (.tcyclerL 2 3 0) (.halt5 0 T 5) (.ctl 0 0 0 inv_69) (.tcyclerL 2 5 1)) (.tcyclerL 2 3 0)) (.branch 0 T 3 (.tcyclerL 0 5 1) (.branch 1 T 4 (.tcyclerL 0 5 1) (.halt5 2 F 6) (.halt5 2 F 5) (.tcyclerR 0 5 0) (.halt5 2 F 6) (.halt5 2 F 5) (.halt5 2 F 9) (.halt5 2 F 6) (.halt5 2 F 5) (.tcyclerR 0 5 0) (.cycler 1 4) (.halt5 2 F 5)) (.tcyclerR 0 5 0) (.tcyclerR 0 4 0) (.branch 2 F 5 (.halt5 1 T 13) (.halt5 1 T 6) (.halt5 1 T 8) (.tcyclerR 3 3 0) (.halt5 1 T 6) (.tcyclerR 0 7 0) (.halt5 1 T 7) (.halt5 1 T 6) (.halt5 1 T 8) (.tcyclerR 3 3 0) (.halt5 1 T 6) (.tcyclerR 0 7 0)) (.branch 2 F 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerR 0 7 0) (.tcyclerR 0 5 0) (.halt5 1 T 7) (.tcyclerR 4 1 0) (.halt5 1 T 6) (.tcyclerR 0 9 0) (.tcyclerR 0 9 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0)) (.branch 1 T 6 (.tcyclerL 4 3 0) (.halt5 2 F 9) (.ctl 1 0 0 inv_49) (.tcyclerR 0 10 1) (.halt5 2 F 9) (.tcyclerR 2 14 1) (.tcyclerL 4 3 0) (.halt5 2 F 9) (.tcyclerL 2 5 1) (.tcyclerL 3 5 0) (.ctl 1 0 0 inv_70) (.tcyclerL 12 7 0)) (.branch 1 T 4 (.tcyclerL 0 5 1) (.halt5 2 F 6) (.halt5 2 F 5) (.halt5 2 F 7) (.halt5 2 F 7) (.tcyclerR 0 6 0) (.halt5 2 F 9) (.halt5 2 F 6) (.halt5 2 F 5) (.cycler 3 2) (.tcyclerR 1 5 1) (.tcyclerR 0 6 0)) (.cycler 2 2) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.branch 2 F 4 (.cycler 3 2) (.halt5 1 T 5) (.tcyclerR 0 6 0) (.tcyclerR 0 5 0) (.halt5 1 T 7) (.tcyclerR 4 1 0) (.tcyclerR 0 7 0) (.halt5 1 T 5) (.tcyclerR 2 3 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0))) (.branch 1 T 3 (.branch 0 T 4 (.tcyclerL 0 5 1) (.halt5 2 F 6) (.halt5 2 F 5) (.tcyclerR 0 5 0) (.halt5 2 F 6) (.halt5 2 F 5) (.tcyclerL 3 3 0) (.halt5 2 F 6) (.halt5 2 F 5) (.tcyclerR 0 5 0) (.cycler 1 4) (.halt5 2 F 5)) (.branch 2 F 6 (.tcyclerL 0 7 1) (.tcyclerL 5 2 0) (.tcyclerL 6 1 0) (.halt5 0 T 7) (.tcyclerL 4 3 0) (.tcyclerL 1 7 0) (.tcyclerL 3 5 0) (.tcyclerL 5 2 0) (.tcyclerL 6 1 0) (.halt5 0 T 7) (.tcyclerL 3 4 0) (.tcyclerL 3 8 0)) (.cycler 1 4) (.tcyclerR 0 4 0) (.branch 2 F 5 (.halt5 0 T 6) (.tcyclerL 7 2 0) (.ctl 0 0 0 inv_71) (.halt5 0 T 6) (.tcyclerR 3 3 0) (.tcyclerR 1 6 1) (.halt5 0 T 6) (.tcyclerL 9 2 0) (.ctl 0 0 0 inv_71) (.halt5 0 T 6) (.tcyclerR 3 3 0) (.tcyclerR 1 6 1)) (.branch 2 F 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.cycler 1 6) (.tcyclerR 0 5 0) (.tcyclerR 3 4 0) (.tcyclerR 4 1 0) (.tcyclerR 3 3 0) (.tcyclerR 1 8 1) (.tcyclerR 1 8 1) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0)) (.branch 0 T 4 (.tcyclerL 0 5 1) (.halt5 2 F 6) (.halt5 2 F 5) (.tcyclerR 0 6 0) (.cycler 3 4) (.tcyclerR 1 5 1) (.tcyclerL 3 3 0) (.halt5 2 F 6) (.halt5 2 F 5) (.tcyclerR 0 6 0) (.cycler 3 2) (.tcyclerR 1 5 1)) (.branch 2 F 6 (.tcyclerL 0 7 1) (.tcyclerL 5 2 0) (.tcyclerL 6 1 0) (.halt5 0 T 7) (.tcyclerL 4 3 0) (.tcyclerL 2 5 1) (.tcyclerL 3 5 0) (.tcyclerL 5 2 0) (.tcyclerL 6 1 0) (.halt5 0 T 7) (.tcyclerL 3 4 0) (.tcyclerL 3 6 0)) (.cycler 2 2) (.tcyclerR 0 4 0) (.tcyclerR 1 3 1) (.branch 2 F 4 (.halt5 0 T 5) (.cycler 3 2) (.tcyclerR 1 5 1) (.tcyclerR 0 5 0) (.tcyclerR 3 4 0) (.tcyclerR 4 1 0) (.halt5 0 T 5) (.tcyclerR 1 6 1) (.tcyclerR 2 3 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0))) (.branch 2 F 4 (.branch 0 T 5 (.tcyclerL 0 7 2) (.halt5 1 T 6) (.tcyclerL 0 10 2) (.tcyclerR 0 6 0) (.ctl 0 2 0 inv_72) (.tcyclerR 0 7 0) (.halt5 1 T 8) (.halt5 1 T 6) (.cycler 2 4) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.cycler 4 2)) (.branch 1 T 5 (.halt5 0 T 6) (.tcyclerL 7 2 0) (.tcyclerL 9 2 0) (.tcyclerR 0 6 0) (.tcyclerL 9 2 0) (.cycler 1 6) (.halt5 0 T 6) (.tcyclerL 7 2 0) (.cycler 2 4) (.tcyclerR 0 6 0) (.tcyclerR 1 5 1) (.cycler 4 2)) (.cycler 3 2) (.tcyclerR 0 5 0) (.branch 1 T 7 (.tcyclerR 0 8 0) (.tcyclerR 1 7 1) (.cycler 4 4) (.tcyclerR 0 8 0) (.tcyclerR 5 3 1) (.tcyclerR 4 4 0) (.halt5 0 T 10) (.tcyclerR 2 8 0) (.cycler 6 2) (.tcyclerR 0 8 0) (.tcyclerR 1 7 1) (.tcyclerR 4 4 0)) (.tcyclerR 4 1 0) (.branch 0 T 5 (.tcyclerL 0 7 2) (.halt5 1 T 6) (.halt5 1 T 11) (.tcyclerR 0 7 0) (.halt5 1 T 6) (.tcyclerR 3 3 0) (.halt5 1 T 8) (.halt5 1 T 6) (.tcyclerR 2 5 0) (.tcyclerR 0 7 0) (.halt5 1 T 6) (.tcyclerR 3 3 0)) (.branch 1 T 5 (.halt5 0 T 6) (.tcyclerL 7 2 0) (.tcyclerL 9 2 0) (.halt5 0 T 6) (.tcyclerR 2 10 0) (.tcyclerR 3 3 0) (.halt5 0 T 6) (.tcyclerL 7 2 0) (.tcyclerR 2 5 0) (.halt5 0 T 6) (.tcyclerR 1 6 1) (.tcyclerR 3 3 0)) (.tcyclerR 2 3 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 1) (.tcyclerR 4 1 0)))
private lemma cert_ok_1_8 : checkTree (initPTM2 true ⟨true, .left, 2⟩) cert_1_8 = true := by rfl
private def cert_1_9 : ProofTree := (.tcyclerR 0 2 0)
private lemma cert_ok_1_9 : checkTree (initPTM2 true ⟨true, .right, 0⟩) cert_1_9 = true := by rfl
private def cert_1_10 : ProofTree := (.tcyclerR 1 1 0)
private lemma cert_ok_1_10 : checkTree (initPTM2 true ⟨true, .right, 1⟩) cert_1_10 = true := by rfl
private def cert_1_11 : ProofTree := (.branch 2 F 2 (.branch 0 T 3 (.tcyclerL 0 5 2) (.branch 1 T 4 (.tcyclerL 0 5 2) (.tcyclerL 5 3 1) (.tcyclerL 0 6 2) (.tcyclerR 0 5 0) (.tcyclerL 5 3 1) (.cycler 0 6) (.tcyclerL 7 3 0) (.halt5 2 T 6) (.halt5 2 T 8) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 5 3 0)) (.branch 2 T 4 (.tcyclerL 0 5 2) (.tcyclerL 0 9 2) (.tcyclerL 0 6 2) (.tcyclerR 0 5 0) (.tcyclerL 0 9 2) (.cycler 0 6) (.halt5 1 T 6) (.halt5 1 T 7) (.tcyclerL 4 6 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 0 8 2)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 0) (.tcyclerR 0 5 0) (.branch 1 T 6 (.tcyclerL 4 3 0) (.tcyclerL 4 6 0) (.halt5 2 T 7) (.tcyclerR 0 10 1) (.tcyclerR 7 5 0) (.halt5 2 T 7) (.tcyclerL 4 3 0) (.halt5 2 T 9) (.halt5 2 T 7) (.tcyclerL 3 5 0) (.ctl 0 1 0 inv_73) (.halt5 2 T 7)) (.branch 1 T 4 (.halt5 2 T 7) (.halt5 2 T 9) (.tcyclerL 0 6 2) (.halt5 2 T 7) (.halt5 2 T 10) (.halt5 2 T 5) (.halt5 2 T 9) (.halt5 2 T 6) (.halt5 2 T 8) (.cycler 3 2) (.tcyclerR 1 5 1) (.halt5 2 T 5)) (.branch 2 T 4 (.tcyclerL 3 5 0) (.halt5 1 T 12) (.tcyclerL 0 6 2) (.tcyclerR 0 10 1) (.halt5 1 T 5) (.tcyclerR 0 7 0) (.halt5 1 T 6) (.halt5 1 T 7) (.tcyclerL 4 6 0) (.cycler 3 2) (.halt5 1 T 5) (.cycler 2 4)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 0) (.cycler 2 2)) (.branch 1 T 3 (.branch 0 T 4 (.tcyclerL 0 5 2) (.tcyclerL 0 8 2) (.tcyclerL 0 9 2) (.tcyclerR 0 5 0) (.cycler 0 8) (.tcyclerL 0 9 2) (.tcyclerL 3 3 0) (.halt5 2 T 6) (.tcyclerL 0 9 2) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 0 7 2)) (.tcyclerL 4 3 0) (.branch 2 T 4 (.tcyclerL 0 5 2) (.tcyclerL 5 4 1) (.tcyclerL 5 4 0) (.tcyclerR 0 5 0) (.tcyclerL 5 4 1) (.tcyclerL 5 4 0) (.tcyclerL 3 3 0) (.tcyclerL 7 4 0) (.tcyclerL 5 4 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 5 4 0)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 0) (.cycler 1 4) (.branch 0 T 4 (.halt5 2 T 7) (.tcyclerL 3 6 0) (.tcyclerL 3 7 0) (.tcyclerR 0 6 0) (.cycler 3 4) (.halt5 2 T 5) (.tcyclerL 3 3 0) (.halt5 2 T 6) (.tcyclerL 3 7 0) (.tcyclerR 0 6 0) (.cycler 3 2) (.halt5 2 T 5)) (.branch 2 T 6 (.halt5 0 T 7) (.tcyclerL 4 3 0) (.tcyclerL 4 7 0) (.halt5 0 T 7) (.tcyclerR 7 5 1) (.ctl 0 0 0 inv_74) (.halt5 0 T 7) (.tcyclerL 4 3 0) (.tcyclerL 4 7 0) (.halt5 0 T 7) (.tcyclerL 3 5 0) (.ctl 0 0 0 inv_74)) (.branch 2 T 4 (.halt5 0 T 8) (.tcyclerL 5 4 1) (.tcyclerL 5 4 0) (.halt5 0 T 5) (.tcyclerL 5 4 0) (.tcyclerL 6 4 0) (.tcyclerL 3 3 0) (.tcyclerL 7 4 0) (.tcyclerL 5 4 0) (.halt5 0 T 5) (.cycler 3 2) (.cycler 2 4)) (.tcyclerR 0 4 0) (.tcyclerR 1 3 0) (.cycler 2 2)) (.branch 2 T 3 (.branch 0 T 4 (.tcyclerL 0 5 2) (.tcyclerL 0 8 2) (.tcyclerL 5 1 0) (.tcyclerR 0 5 0) (.cycler 0 8) (.tcyclerL 5 1 0) (.halt5 1 T 6) (.tcyclerL 3 3 0) (.tcyclerL 5 1 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 0 7 2)) (.branch 1 T 4 (.tcyclerL 0 5 2) (.tcyclerL 5 3 1) (.tcyclerL 5 1 0) (.tcyclerR 0 5 0) (.tcyclerL 5 3 1) (.tcyclerL 5 1 0) (.halt5 0 T 7) (.tcyclerL 3 3 0) (.tcyclerL 5 1 0) (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 5 3 0)) (.tcyclerL 5 1 0) (.tcyclerR 0 4 0) (.tcyclerR 1 3 0) (.tcyclerL 7 1 0) (.branch 0 T 4 (.tcyclerL 0 10 2) (.halt5 1 T 9) (.tcyclerL 5 1 0) (.tcyclerR 0 6 0) (.halt5 1 T 5) (.halt5 1 T 7) (.halt5 1 T 6) (.tcyclerL 3 3 0) (.tcyclerL 5 1 0) (.tcyclerR 0 6 0) (.halt5 1 T 5) (.cycler 3 2)) (.branch 1 T 4 (.halt5 0 T 9) (.tcyclerL 3 6 0) (.tcyclerL 5 1 0) (.halt5 0 T 5) (.tcyclerR 3 7 1) (.cycler 3 4) (.halt5 0 T 7) (.tcyclerL 3 3 0) (.tcyclerL 5 1 0) (.halt5 0 T 5) (.tcyclerR 1 5 1) (.cycler 3 2)) (.tcyclerL 5 1 0) (.tcyclerR 0 4 0) (.tcyclerR 1 3 0) (.cycler 2 2)) (.tcyclerR 0 3 0) (.tcyclerR 1 2 0) (.tcyclerR 2 1 0) (.branch 0 T 3 (.tcyclerL 0 5 2) (.branch 1 T 4 (.tcyclerL 0 5 2) (.tcyclerL 5 3 1) (.halt5 2 T 8) (.tcyclerR 0 7 0) (.halt5 2 T 6) (.halt5 2 T 8) (.tcyclerL 7 3 0) (.halt5 2 T 6) (.halt5 2 T 8) (.tcyclerR 0 7 0) (.halt5 2 T 6) (.tcyclerL 5 3 0)) (.branch 2 T 4 (.tcyclerL 0 5 2) (.halt5 1 T 10) (.halt5 1 T 7) (.halt5 1 T 6) (.halt5 1 T 14) (.halt5 1 T 7) (.halt5 1 T 6) (.halt5 1 T 7) (.halt5 1 T 7) (.halt5 1 T 6) (.tcyclerR 1 6 1) (.halt5 1 T 9)) (.tcyclerR 0 5 0) (.branch 1 T 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.halt5 2 T 11) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 4 3 0) (.cycler 3 4) (.halt5 2 T 6) (.halt5 2 T 11) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.branch 2 T 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.halt5 1 T 10) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.halt5 1 T 7) (.halt5 1 T 6) (.halt5 1 T 7) (.halt5 1 T 10) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.branch 1 T 6 (.tcyclerL 4 3 0) (.tcyclerL 4 6 0) (.halt5 2 T 7) (.tcyclerR 0 13 1) (.tcyclerR 7 6 0) (.halt5 2 T 7) (.tcyclerL 4 3 0) (.halt5 2 T 9) (.halt5 2 T 7) (.tcyclerL 3 5 0) (.ctl 0 1 0 inv_75) (.halt5 2 T 7)) (.branch 1 T 4 (.halt5 2 T 7) (.halt5 2 T 9) (.halt5 2 T 8) (.halt5 2 T 7) (.halt5 2 T 11) (.halt5 2 T 5) (.halt5 2 T 9) (.halt5 2 T 6) (.halt5 2 T 8) (.cycler 3 2) (.tcyclerR 1 6 1) (.halt5 2 T 5)) (.branch 2 T 4 (.tcyclerL 3 5 0) (.halt5 1 T 10) (.halt5 1 T 7) (.halt5 1 T 8) (.halt5 1 T 5) (.halt5 1 T 9) (.halt5 1 T 6) (.halt5 1 T 7) (.halt5 1 T 7) (.cycler 3 2) (.halt5 1 T 5) (.tcyclerR 2 5 2)) (.tcyclerR 0 5 0) (.branch 1 T 4 (.tcyclerR 1 5 0) (.tcyclerL 5 5 0) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 4 3 0) (.cycler 3 2) (.halt5 2 T 8) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.branch 2 T 4 (.cycler 2 4) (.halt5 1 T 5) (.halt5 1 T 9) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.halt5 1 T 7) (.cycler 3 2) (.halt5 1 T 5) (.halt5 1 T 9) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1))) (.branch 1 T 3 (.branch 0 T 4 (.tcyclerL 0 5 2) (.halt5 2 T 10) (.halt5 2 T 7) (.tcyclerR 0 8 0) (.halt5 2 T 6) (.halt5 2 T 7) (.tcyclerL 3 3 0) (.halt5 2 T 6) (.halt5 2 T 7) (.tcyclerR 0 8 0) (.halt5 2 T 6) (.halt5 2 T 9)) (.tcyclerL 4 3 0) (.branch 2 T 4 (.tcyclerL 0 5 2) (.tcyclerL 7 4 0) (.tcyclerL 4 4 0) (.tcyclerR 0 8 0) (.ctl 0 0 0 inv_22) (.tcyclerR 8 3 0) (.tcyclerL 3 3 0) (.tcyclerL 5 4 1) (.tcyclerL 4 4 0) (.tcyclerR 0 8 0) (.tcyclerR 1 6 1) (.tcyclerL 2 8 0)) (.branch 0 T 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.halt5 2 T 10) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.halt5 2 T 7) (.tcyclerR 0 7 0) (.halt5 2 T 6) (.halt5 2 T 10) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.tcyclerR 1 4 0) (.branch 2 T 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 7 4 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 4 3 0) (.halt5 0 T 10) (.cycler 3 4) (.tcyclerL 7 4 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.branch 0 T 4 (.halt5 2 T 7) (.tcyclerL 3 6 0) (.halt5 2 T 7) (.tcyclerR 0 7 0) (.cycler 3 4) (.halt5 2 T 5) (.tcyclerL 3 3 0) (.halt5 2 T 6) (.halt5 2 T 7) (.tcyclerR 0 7 0) (.cycler 3 2) (.halt5 2 T 5)) (.branch 2 T 6 (.halt5 0 T 7) (.tcyclerL 4 3 0) (.tcyclerL 5 4 1) (.halt5 0 T 7) (.tcyclerR 7 8 1) (.tcyclerR 8 3 0) (.halt5 0 T 7) (.tcyclerL 4 3 0) (.tcyclerL 5 4 1) (.halt5 0 T 7) (.tcyclerL 3 5 0) (.ctl 0 0 0 inv_76)) (.branch 2 T 4 (.halt5 0 T 8) (.tcyclerL 7 4 0) (.tcyclerL 4 4 0) (.halt5 0 T 5) (.tcyclerL 5 6 0) (.tcyclerR 6 3 0) (.tcyclerL 3 3 0) (.tcyclerL 5 4 1) (.tcyclerL 4 4 0) (.halt5 0 T 5) (.cycler 3 2) (.tcyclerR 2 5 2)) (.branch 0 T 4 (.tcyclerL 0 7 2) (.tcyclerR 0 6 0) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.halt5 2 T 7) (.tcyclerL 3 5 1) (.cycler 3 2) (.halt5 2 T 5) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.tcyclerR 1 4 0) (.branch 2 T 4 (.halt5 0 T 5) (.cycler 2 4) (.tcyclerL 5 4 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 4 3 0) (.halt5 0 T 5) (.cycler 3 2) (.tcyclerL 5 4 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1))) (.branch 2 T 3 (.branch 0 T 4 (.tcyclerL 0 5 2) (.halt5 1 T 12) (.tcyclerL 5 1 0) (.halt5 1 T 6) (.tcyclerR 5 7 0) (.tcyclerL 5 1 0) (.halt5 1 T 6) (.tcyclerL 3 3 0) (.tcyclerL 5 1 0) (.halt5 1 T 6) (.tcyclerR 1 7 1) (.tcyclerL 2 9 0)) (.branch 1 T 4 (.tcyclerL 0 5 2) (.tcyclerL 5 3 1) (.tcyclerL 5 1 0) (.tcyclerR 0 7 0) (.tcyclerL 8 3 1) (.tcyclerL 5 1 0) (.halt5 0 T 7) (.tcyclerL 3 3 0) (.tcyclerL 5 1 0) (.tcyclerR 0 7 0) (.tcyclerR 1 7 1) (.tcyclerL 5 3 0)) (.tcyclerL 5 1 0) (.branch 0 T 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 8 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerL 12 1 0) (.halt5 1 T 6) (.tcyclerR 0 7 0) (.tcyclerL 8 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.branch 1 T 4 (.tcyclerR 0 5 0) (.cycler 1 4) (.tcyclerL 8 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerL 12 1 0) (.halt5 0 T 7) (.tcyclerR 1 6 0) (.tcyclerL 8 1 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.tcyclerL 12 1 0) (.branch 0 T 4 (.tcyclerL 0 10 2) (.halt5 1 T 9) (.tcyclerL 5 1 0) (.tcyclerR 0 7 0) (.halt5 1 T 5) (.halt5 1 T 7) (.halt5 1 T 6) (.tcyclerL 3 3 0) (.tcyclerL 5 1 0) (.tcyclerR 0 7 0) (.halt5 1 T 5) (.cycler 3 2)) (.branch 1 T 4 (.halt5 0 T 9) (.tcyclerL 3 6 0) (.tcyclerL 5 1 0) (.halt5 0 T 5) (.tcyclerR 3 8 1) (.cycler 3 4) (.halt5 0 T 7) (.tcyclerL 3 3 0) (.tcyclerL 5 1 0) (.halt5 0 T 5) (.tcyclerR 1 6 1) (.cycler 3 2)) (.tcyclerL 5 1 0) (.branch 0 T 4 (.tcyclerL 0 7 2) (.halt5 1 T 5) (.tcyclerR 0 6 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 0 10 0) (.halt5 1 T 8) (.halt5 1 T 5) (.cycler 3 2) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.branch 1 T 4 (.halt5 0 T 5) (.tcyclerL 5 5 0) (.tcyclerR 1 5 0) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 1 9 0) (.halt5 0 T 5) (.tcyclerL 3 5 1) (.cycler 3 2) (.tcyclerR 0 5 0) (.tcyclerR 1 4 0) (.tcyclerR 2 3 1)) (.tcyclerR 2 3 1)) (.tcyclerR 0 3 0) (.tcyclerR 1 2 0) (.tcyclerR 2 1 0))
private lemma cert_ok_1_11 : checkTree (initPTM2 true ⟨true, .right, 2⟩) cert_1_11 = true := by rfl

private def initPTM_loop0 (w0 : Bool) : PTM where
  t00 := some ⟨w0, .right, 0⟩
  t01 := none; t10 := none; t11 := none; t20 := none; t21 := none
private lemma loop0_ok_false : checkTree (initPTM_loop0 false) (.tcyclerR 0 1 0) = true := by rfl
private lemma loop0_ok_true  : checkTree (initPTM_loop0 true)  (.tcyclerR 0 1 0) = true := by rfl
private lemma bb3_upper_bound_norm (M : Machine Bool (Fin 3)) (hH : M.IsHalting)
    (w0 : Bool) (h00 : M 0 false = some (some 1, Stmt.write w0 .right)) :
    ∃ k ≤ 21, M.HaltsAfter (Machine.init []) k := by
  have h1 : M.multiStep (Machine.init []) 1 =
      some (ZCfg.mk 1 [w0] false []).toCfg := by
    rw [Machine.multiStep_one, Machine.init, Machine.step]
    have hhead : (Tape.mk₁ ([] : List Bool)).head = false := rfl
    have hdef : (default : Fin 3) = 0 := rfl
    rw [hdef, hhead, h00]
    rfl
  cases h10 : M 1 false with
  | none =>
    refine ⟨1, by omega, ?_⟩
    rw [Machine.HaltsAfter, Machine.multiStep_succ, h1, Option.bind_some]
    simp [ZCfg.toCfg, Machine.step, h10]
  | some v10 =>
    rcases v10 with ⟨q10, ⟨w1, d1⟩⟩
    cases q10 with
    | none =>
      refine ⟨2, by omega, ?_⟩
      rw [Machine.HaltsAfter, Machine.multiStep_succ, Machine.multiStep_succ, h1, Option.bind_some]
      simp [ZCfg.toCfg, Machine.step, h10]
    | some ns1 =>
      have hmatch : (initPTM2 w0 ⟨w1, d1, ns1⟩).Matches M := by
        intro st c a hget
        fin_cases st <;> cases c <;> simp [initPTM2, PTM.get] at hget
        · subst hget; exact h00
        · subst hget; exact h10
      cases w0 <;> cases w1 <;> cases d1 <;> fin_cases ns1
      · exact checkTree_sound cert_0_0 _ M hmatch cert_ok_0_0 hH
      · exact checkTree_sound cert_0_1 _ M hmatch cert_ok_0_1 hH
      · exact checkTree_sound cert_0_2 _ M hmatch cert_ok_0_2 hH
      · exact checkTree_sound cert_0_3 _ M hmatch cert_ok_0_3 hH
      · exact checkTree_sound cert_0_4 _ M hmatch cert_ok_0_4 hH
      · exact checkTree_sound cert_0_5 _ M hmatch cert_ok_0_5 hH
      · exact checkTree_sound cert_0_6 _ M hmatch cert_ok_0_6 hH
      · exact checkTree_sound cert_0_7 _ M hmatch cert_ok_0_7 hH
      · exact checkTree_sound cert_0_8 _ M hmatch cert_ok_0_8 hH
      · exact checkTree_sound cert_0_9 _ M hmatch cert_ok_0_9 hH
      · exact checkTree_sound cert_0_10 _ M hmatch cert_ok_0_10 hH
      · exact checkTree_sound cert_0_11 _ M hmatch cert_ok_0_11 hH
      · exact checkTree_sound cert_1_0 _ M hmatch cert_ok_1_0 hH
      · exact checkTree_sound cert_1_1 _ M hmatch cert_ok_1_1 hH
      · exact checkTree_sound cert_1_2 _ M hmatch cert_ok_1_2 hH
      · exact checkTree_sound cert_1_3 _ M hmatch cert_ok_1_3 hH
      · exact checkTree_sound cert_1_4 _ M hmatch cert_ok_1_4 hH
      · exact checkTree_sound cert_1_5 _ M hmatch cert_ok_1_5 hH
      · exact checkTree_sound cert_1_6 _ M hmatch cert_ok_1_6 hH
      · exact checkTree_sound cert_1_7 _ M hmatch cert_ok_1_7 hH
      · exact checkTree_sound cert_1_8 _ M hmatch cert_ok_1_8 hH
      · exact checkTree_sound cert_1_9 _ M hmatch cert_ok_1_9 hH
      · exact checkTree_sound cert_1_10 _ M hmatch cert_ok_1_10 hH
      · exact checkTree_sound cert_1_11 _ M hmatch cert_ok_1_11 hH

private lemma bb3_upper_bound_right (M : Machine Bool (Fin 3)) (hH : M.IsHalting)
    (q0 : Option (Fin 3)) (w0 : Bool) (h00 : M 0 false = some (q0, Stmt.write w0 .right)) :
    ∃ k ≤ 21, M.HaltsAfter (Machine.init []) k := by
  cases q0 with
  | none =>
    refine ⟨1, by omega, ?_⟩
    rw [Machine.HaltsAfter, Machine.multiStep_succ, Machine.multiStep_one, Machine.init, Machine.step]
    have hhead : (Tape.mk₁ ([] : List Bool)).head = false := rfl
    have hdef : (default : Fin 3) = 0 := rfl
    rw [hdef, hhead, h00]
    rfl
  | some ns0 =>
    fin_cases ns0
    · -- ns0 = 0: infinite rightward loop in state 0
      have hmatch : (initPTM_loop0 w0).Matches M := by
        intro st c a hget
        fin_cases st <;> cases c <;> simp [initPTM_loop0, PTM.get] at hget
        subst hget; exact h00
      cases w0
      · exact checkTree_sound (.tcyclerR 0 1 0) _ M hmatch loop0_ok_false hH
      · exact checkTree_sound (.tcyclerR 0 1 0) _ M hmatch loop0_ok_true hH
    · -- ns0 = 1: direct
      exact bb3_upper_bound_norm M hH w0 h00
    · -- ns0 = 2: swap states 1 and 2 via Equiv.swap 1 2
      let eΛ : Fin 3 ≃ Fin 3 := Equiv.swap (1 : Fin 3) (2 : Fin 3)
      have heΓ : (Equiv.refl Bool) default = default := rfl
      have heΛ : eΛ default = default := by decide
      let M' : Machine Bool (Fin 3) := bb3_mapMachine (Equiv.refl Bool) eΛ M
      have hH' : M'.IsHalting :=
        (bb3_isHalting_mapMachine (Equiv.refl Bool) heΓ eΛ heΛ M).mpr hH
      have h00' : M' 0 false = some (some 1, Stmt.write w0 .right) := by
        dsimp only at h00
        have hs0 : eΛ.symm 0 = 0 := by decide
        have hs2 : eΛ 2 = 1 := by decide
        simp [M', bb3_mapMachine, hs0, h00, hs2]
      obtain ⟨k, hk, hka⟩ := bb3_upper_bound_norm M' hH' w0 h00'
      refine ⟨k, hk, ?_⟩
      rw [Machine.HaltsAfter] at hka ⊢
      have hinit := bb3_mapCfg_init (Equiv.refl Bool) heΓ eΛ heΛ
      dsimp only [M'] at hka
      rw [← hinit, bb3_multiStep_mapMachine (Equiv.refl Bool) heΓ eΛ M, Option.map_eq_none_iff] at hka
      exact hka

end BB3Proof

/-- The value of the Busy Beaver function for 3 states is 21. -/
theorem BB_3 : BB 3 = 21 := by
  have hle : ∀ N : ℕ, N ∈ { N : ℕ | ∃ C : Candidate 3, C.M.haltingNumber = N } → N ≤ 21 := by
    rintro N ⟨C, hN⟩
    obtain ⟨eΓ, heΓ⟩ := @bb3_exists_pointed_equiv_bool C.Γ C.Γ_fintype C.Γ_inhabited C.Γ_card
    obtain ⟨eΛ, heΛ⟩ := @bb3_exists_pointed_equiv_fin3 C.Λ C.Λ_fintype C.Λ_inhabited C.Λ_card
    let M₁ : Machine Bool (Fin 3) :=
      @bb3_mapMachine C.Γ Bool C.Λ (Fin 3) C.Γ_inhabited _ C.Λ_inhabited _ eΓ eΛ C.M
    have hH₁ : M₁.IsHalting :=
      (@bb3_isHalting_mapMachine C.Γ Bool C.Λ (Fin 3) C.Γ_inhabited _ C.Λ_inhabited _
        eΓ heΓ eΛ heΛ C.M).mpr C.M_isHalting
    have hnum₁ : M₁.haltingNumber = (N : ENat) := by
      rw [← hN]
      exact @bb3_haltingNumber_mapMachine C.Γ Bool C.Λ (Fin 3) C.Γ_inhabited _ C.Λ_inhabited _
        eΓ heΓ eΛ heΛ C.M
    have hex : ∃ k ≤ 21, M₁.HaltsAfter (Machine.init []) k := by
      cases h00 : M₁ 0 false with
      | none =>
        exact ⟨0, by omega, by
          rw [Machine.haltsAfter_zero_iff]; change (M₁ 0 false).map _ = none; simp [h00]⟩
      | some v =>
        rcases v with ⟨q', ⟨w, d⟩⟩
        cases d with
        | right =>
          exact bb3_upper_bound_right M₁ hH₁ q' w h00
        | left =>
          have hH₂ : (flipMachine M₁).IsHalting := (isHalting_flipMachine M₁).mpr hH₁
          have h00_flip : (flipMachine M₁) 0 false = some (q', Stmt.write w .right) := by
            simp [flipMachine, h00, flipDir]
          obtain ⟨k, hk, hka⟩ := bb3_upper_bound_right (flipMachine M₁) hH₂ q' w h00_flip
          refine ⟨k, hk, ?_⟩
          rw [Machine.HaltsAfter, ← flipCfg_init (Γ := Bool) (Λ := Fin 3)] at hka
          rw [multiStep_flipMachine, Option.map_eq_none_iff] at hka
          exact hka
    obtain ⟨k, hk, hka⟩ := hex
    have hle_enat : M₁.haltingNumber ≤ (k : ENat) := by
      unfold Machine.haltingNumber
      exact sInf_le ⟨k, hka, rfl⟩
    rw [hnum₁] at hle_enat
    have hNle : N ≤ k := by exact_mod_cast hle_enat
    omega
  apply le_antisymm
  · exact csSup_le ⟨21, bb3_lower_bound⟩ hle
  · exact le_csSup ⟨21, hle⟩ bb3_lower_bound

end BusyBeaver
