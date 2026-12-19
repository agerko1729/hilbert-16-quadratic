import AscendDuneRest261
import AscendDuneQuarter261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

namespace Equal
open FourCycles (Params)
open Bautin.Sky (Mismatch Flight)
open Bautin (model)
local notation "WW" => FourCycles.Saddle.W
local notation "FF" => FourCycles.Saddle.F
local notation "JJ" => FourCycles.Saddle.J
local notation "SS" => FourCycles.Saddle.S
local notation "PP" => FourCycles.Saddle.pole
variable {c : Params} {l r : ℝ}

def pair : Bool → Params
  | false => ⟨1/2,-3/8,1,-7/9,55/36⟩
  | true => ⟨1/4,-5/27,3,-3881/2700,5881/900⟩
def peer : Bool → ℝ | false=> -3 | true=> -10
def rem : Bool→ℝ→ℝ
  | false,y=> y^2+2/27*y+1/9
  | true,y=> y^2+381/500*y+9/50
def companion (b : Bool) : Plane := ((pair b).xNull (peer b),peer b)
variable (b : Bool)
theorem level : Level (pair b) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> cases b <;>
    norm_num [pair,Params.θ,Params.α,Params.β,Params.R,Params.xNull,Params.k]
theorem mismatch : Mismatch (pair b) := by
  cases b
  · exact half (level false) rfl rfl
  exact quarter (level true) rfl rfl
theorem passive : (companion b).2<0 ∧ (pair b).field.eval (companion b)=0 := by
  have ht : peer b<0 := by cases b <;> norm_num [peer]
  refine ⟨ht,?_⟩
  rw [companion,Params.field_nullcline _ ht.ne]
  cases b <;> norm_num [pair,peer,Params.R,Params.xNull]
theorem factorize {y : ℝ} (hy : y≠0) :
    y^2*(pair b).R y=(pair b).C*(y-(pair b).A)*(y-peer b)*rem b y := by
  cases b <;> simp only [pair,rem,peer,Params.R,Params.xNull]
  all_goals field_simp;ring
theorem rem_pos (y : ℝ) : 0<rem b y := by
  cases b <;> simp only [rem]
  · linarith only [sq_nonneg (27*y+1)]
  linarith only [sq_nonneg (1000*y+381)]
theorem only {y : ℝ} (hy : y≠0) (he : (pair b).R y=0) : y=(pair b).A ∨ y=peer b := by
  have hh := factorize b hy
  rw [he,mul_zero,eq_comm,mul_eq_zero] at hh
  rcases mul_eq_zero.mp (hh.resolve_right (rem_pos b y).ne') with hk|hk
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left (level b).down.ne))
  exact Or.inr (sub_eq_zero.mp hk)
theorem pure : Pure (model (pair b)) := by
  rintro ⟨x,y⟩ hh
  obtain ⟨hn,he,hr,_,_⟩ := station (level b).toSun ((evalu _ _).trans hh)
  change x=(pair b).xNull y at he
  have hv : y=(pair b).A ∨ y=peer b := only b hn hr
  rw [he,←determinant]
  rcases hv with hv|hv <;> rw [hv] <;> cases b <;>
    norm_num [pair,peer,Params.xNull,FourCycles.Field.det,Params.field,FourCycles.Poly.dx,FourCycles.Poly.dy]
theorem rest : Rest (pair b) := by
  have h := level b
  refine ⟨h.toSun,h.weak,h.away,?_⟩
  cases b <;> norm_num [pair,vertex,Params.t,FourCycles.Field.det,Params.field,FourCycles.Poly.dx,FourCycles.Poly.dy]
end Equal
end Chambers.Ascend.Dune
