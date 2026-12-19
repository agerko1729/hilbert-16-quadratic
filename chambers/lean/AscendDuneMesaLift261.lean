import AscendDuneMesaCut261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Mesa
open Bautin.Sky (g off railA res)
open Bautin.Sky.Flight (run)
open Arch.Arc
variable {p:Params} (u:Flight p) {a b t s:ℝ}
local notation "N" => Bautin.Sky.slope
local notation "δ₀"=>Bautin.Sky.dip

open Course (Lift)
open Bautin.Sky.Pull (RV QV)
open FourCycles.Variation (κ)
variable {d n l:ℝ}
def kick (p:Params) (b k:ℝ):Base:=b • Course.wind p+(0,k*(1-p.A),-k*p.A)
def lift (w:Sun p) (b k:ℝ) (hd:0<d) (hn:1≤n) (hl:0<l):Lift u where
  f y:=b*(Braid.tail u w).f y-k*pulse d n l y
  g y:=b*(Braid.tail u w).g y-k*rate d n l y
  slope _ hy:=((((Braid.tail u w).slope _ hy).const_mul b).fun_sub ((pulse_D (l:=l) hd (zero_lt_one.trans_le hn) hy).const_mul k)).congr_deriv (by ring)
  bounded:=by
    obtain ⟨B,hB⟩:=(Braid.tail u w).bounded
    obtain ⟨C,hC⟩:=size_cut hd hn hl
    refine ⟨|b| * B+|k| * C,fun y hy=>?_⟩
    have he {s t:ℝ} (hs:|(1+y)*s|≤B) (ht:|(1+y)*t|≤C):|(1+y)*(b*s-k*t)|≤|b| * B+|k| * C:=by
      rw [show (1+y)*(b*s-k*t)=b*((1+y)*s)-k*((1+y)*t) by ring]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul k]
      exact add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
    exact ⟨he (hB _ hy).1 (hC _ hy).1,he (hB _ hy).2 (hC _ hy).2⟩
theorem act (w:Sun p) (b k:ℝ) (hd:0<d) (hn:1≤n) (hl:0<l) (v:Base) (hv:v.1=(kick p b k).1) (hy:0<y):
    k*y^2+(lift u w b k hd hn hl).act v y=
      b*(κ p*p.k/p.A*y+Course.rem u y*Q u y)+k*(pressure u d n l y+bonus p y)
      +(v.2.1-(kick p b k).2.1)*y+v.2.2-(kick p b k).2.2:=by
  have he:=Braid.tail_act u w hy
  simp only [Lift.act,Course.signal,RV,QV] at he ⊢
  rw [hv]
  dsimp [lift,kick,pressure,test,drag,Q]
  linear_combination b*he
theorem base_act (w:Sun p) (hk:0≤κ p) (hy:0<y):0≤κ p*p.k/p.A*y+Course.rem u y*Q u y:=by
  have hr:0<Q u y:=u.run_pos hy
  have hv:=w.k_pos
  have hp:=w.pos
  unfold Course.rem;positivity

end Mesa

end Chambers.Ascend.Dune
