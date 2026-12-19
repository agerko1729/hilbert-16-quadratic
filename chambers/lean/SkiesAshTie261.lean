import SkiesLarchSink261
import AscendDuneHalf261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

open Bautin.Sky (Flight Mismatch)
open FourCycles.Saddle (S F J Jd heightD J_deriv F_deriv_regular S_pos)
def count (p:Params):=3*p.k-2
def drive (p:Params) (y:ℝ):= -2*p.q*F p y - p.A^(count p)/(FourCycles.Saddle.J p y)^2
def force (p:Params) (y:ℝ):= 2*p.q*(y-p.A)*(1+y)/(y*(S p y)^2)*(y^(count p)-p.A^(count p))
theorem slope (h:Rest p) (ha:p.q*p.A=p.k) (hy:0<y):HasDerivAt (drive p) (force p y) y:=by
  have hq:=h.left
  have hY:=S_pos p hy
  have hf:=F_deriv_regular p h.k_pos.ne' hq.ne' (by positivity) hy
  have hj:=J_deriv p hy
  have he:y^count p=(S p y)^3/y^2:=by
    rw [count,Real.rpow_sub hy,show 3*p.k=p.k*(3:ℕ) by ring,Real.rpow_mul_natCast hy.le,Real.rpow_two];rfl
  have hs:FourCycles.Saddle.J p y≠0:=(div_pos hY (add_pos zero_lt_one hy)).ne'
  apply ((hf.const_mul (-2*p.q)).fun_sub ((hasDerivAt_const y (p.A^count p)).fun_div (hj.pow 2) (pow_ne_zero 2 hs))).congr_deriv
  simp only [force,he,Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat,Jd,FourCycles.Saddle.J,heightD,←ha]
  field_simp;ring
theorem positive (h:Rest p) (hq:p.q<1/3) (hy:0<y) (hn:y≠p.A):0<force p y:=by
  have hc:0<count p:=by unfold count Params.k;linarith only [hq]
  have he:0<(y-p.A)*(y^count p-p.A^count p):=by
    rcases hn.lt_or_gt with ht|ht
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (Real.rpow_lt_rpow hy.le ht hc))
    exact mul_pos (sub_pos.mpr ht) (sub_pos.mpr (Real.rpow_lt_rpow h.pos.le ht hc))
  have ht:=h.left;have hv:=S_pos p hy
  unfold force
  rw [show 2*p.q*(y-p.A)*(1+y)/(y*S p y^2)*(y^count p-p.A^count p)=
    (2*p.q*(1+y)/(y*S p y^2))*((y-p.A)*(y^count p-p.A^count p)) by ring]
  exact mul_pos (by positivity) he
theorem rise (h:Rest p) (hq:p.q<1/3) (ha:p.q*p.A=p.k)
    (hx:0<x) (hy:x<y) (hn:p.A∉Ioo x y):drive p x<drive p y:=by
  have hh:StrictMonoOn (drive p) (Icc x y):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun _ ht=>(slope h ha (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    intro z hz;rw [interior_Icc] at hz
    have he:=hx.trans hz.1
    rw [(slope h ha he).deriv]
    exact positive h hq he (fun e=>hn (e ▸ hz))
  exact hh (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy
theorem mismatch (h:Rest p) (hq:p.q<1/3) (ht:p.θ=0) (hg:grade p=0):Mismatch p:=by
  have ha:p.q*p.A=p.k:=by
    rw [h.grade,score,ht,mul_zero,add_zero] at hg
    exact sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_right h.away.ne')
  intro l r hl hu hv hh hw
  obtain ⟨hF,hJ⟩:=Dune.Equal.compare h.range h.left ht hl hu hv hh hw
  rw [h.pole,zero_mul,zero_mul,add_zero,add_zero] at hJ
  have hE:=mul_left_cancel₀ h.away.ne' hJ
  have he:drive p l=drive p r:=by rw [drive,drive,hF,hE]
  exact ((rise h hq ha hl hu (by simp)).trans (rise h hq ha h.pos hv (by simp))).ne he
end Chambers.Skies.Median.Haven.Ash