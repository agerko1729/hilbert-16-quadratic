import AscendDuneLoomBeam261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Wall
open Bautin.Sky (slope first_sign dual_rail first_weight res_expand)

variable {a:ℝ} {s:ℝ→Plane} {u:Flight p}
local notation "pole" => Bautin.Sky.dip
local notation "N" => Bautin.Sky.slope

open Joint (Maps)
variable {J:Maps} {D:Point→ℝ} {β:Point}

theorem flat {f g:ℝ→ℝ} (h:0<T) (he:f T=f 0)
    (hf:∀t∈Icc 0 T,HasDerivAt f (g t) t) (hg:∀t∈Icc 0 T,0≤g t):∀t∈Icc 0 T,g t=0:=by
  have hm:MonotoneOn f (Icc 0 T):=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht=>(hf _ ht).continuousAt.continuousWithinAt)
      (fun t ht=>(hf _ (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht=>(hf _ (interior_subset ht)).deriv.trans_ge (hg _ (interior_subset ht)))
  have hr:EqOn f (fun _=>f 0) (Icc 0 T):=fun t ht=>
    le_antisymm ((hm ht ⟨h.le,le_rfl⟩ ht.2).trans_eq he) (hm ⟨le_rfl,h.le⟩ ht ht.1)
  intro t ht
  have ha:HasDerivWithinAt f 0 (Icc 0 T) t:=(hasDerivWithinAt_const t _ _).congr hr (hr ht)
  exact ((hf t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h t ht)).symm.trans
    (ha.derivWithin (uniqueDiffOn_Icc h t ht))

def primitive (p:Params) (a y:ℝ):=a*y^3/3+off p*y^2/2+(Bautin.Sky.g p-pole p)*y
theorem primitive_D (he:poly p a (s t)=0) (hs:HasDerivAt s (p.field.eval (s t)) t):
    HasDerivAt (fun r=>primitive p a (s r).2) ((p.field.eval (s t)).2^2) t:=by
  have hd:HasDerivAt (fun r=>(s r).2) (p.field.eval (s t)).2 t:=hs.snd
  apply (((((hd.fun_pow 3).const_mul a).div_const 3).fun_add
    (((hd.fun_pow 2).const_mul (off p)).div_const 2)).fun_add (hd.const_mul _)).congr_deriv
  simp only [Params.field_eval,Bautin.Sky.g]
  unfold poly at he
  linear_combination -((s t).1*(s t).2+p.A/(1+2*p.q))*he

theorem black (h:Joint.Regular J p D β) (w:LargerSide p) (hb:β.2=base p)
    (hz:D β=0) (he:col D rad β=0) (e:Level p a):False:=by
  let s:=J.run β
  let T:=J.time β
  let k:=2*(1+p.q)/(1+2*p.q)
  let q:=fun t=>Real.exp (k*Real.log (J.weight p β t))
  let f:=fun t=>q t*poly p a (s t)^2
  let v:=fun t=>k*p.field.trace (s t)-2*coeff p a (s t)
  have hq:=w.left
  have hW:0<1+2*p.q:=by positivity
  have ht:0<T:=h.period_pos
  have hC:s T=s 0:=h.closed hz
  have hv {t:ℝ} (ht:t∈Icc 0 T):0<v t:=by
    have hA:=excess (a:=a) w (s t)
    have he:0<(1+p.q)*p.field.trace (s t)-(1+2*p.q)*coeff p a (s t):=
      hA.trans_gt (mul_pos (e.pos w) (h.upper t ht))
    have he':v t*(1+2*p.q)=2*((1+p.q)*p.field.trace (s t)-(1+2*p.q)*coeff p a (s t)):=by unfold v k;field_simp
    exact pos_of_mul_pos_left (he'.trans_gt (mul_pos zero_lt_two he)) hW.le
  have hs {t:ℝ} (ht:t∈Icc 0 T):HasDerivAt s (p.field.eval (s t)) t:=by simpa only [hb,original] using h.solution ht
  have hd:∀t∈Icc 0 T,HasDerivAt (fun t=> -f t) (v t*f t) t:=by
    intro t ht
    have hu:=h.weightD ht
    rw [hb,original] at hu
    have hp:0<J.weight p β t:=Real.exp_pos _
    have he:=e.derivative w (hs ht)
    have hh:HasDerivAt q (q t*(k*(-p.field.trace (s t)))) t:=by
      apply (((hu.log hp.ne').const_mul k).exp).congr_deriv
      rw [mul_div_cancel_right₀ _ hp.ne']
    apply (hh.fun_mul (he.fun_pow 2)).fun_neg.congr_deriv
    simp only [v,f,Function.comp_apply];ring
  have he':f T=f 0:=by simp [f,hC,q,T,Basin.weighted_unit h hz he,Joint.Regular.weight_zero]
  have hF:=flat (f:=fun t=> -f t) (g:=fun t=>v t*f t) ht (congrArg Neg.neg he') hd (fun t ht=>mul_nonneg (hv ht).le (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
  have hc {t:ℝ} (ht:t∈Icc 0 T):poly p a (s t)=0:=by
    have he: f t=0:=(mul_eq_zero.mp (hF t ht)).resolve_left (hv ht).ne'
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (Real.exp_pos _).ne')
  have h₀:(0:ℝ)∈Icc 0 T:=⟨le_rfl,ht.le⟩
  have hY {t:ℝ} (ht':t∈Icc 0 T):(p.field.eval (s t)).2=0:=
    sq_eq_zero_iff.mp (flat (f:=fun t=>primitive p a (s t).2) ht (by rw [hC])
      (fun t ht=>primitive_D (hc ht) (hs ht)) (fun t _=>sq_nonneg _) t ht')
  have hx:HasDerivAt (fun t=>(s t).1) (p.field.eval (s 0)).1 0:=(hs h₀).fst
  have hy:HasDerivAt (fun t=>(s t).2) (p.field.eval (s 0)).2 0:=(hs h₀).snd
  have he:=((e.derivative w (hs h₀)).unique
    (((((hx.fun_sub (hy.const_mul a)).sub_const (off p)).fun_mul hy).add_const (pole p))))
  rw [hc h₀,hY h₀] at he
  have hX:(p.field.eval (s 0)).1=0:=by
    apply (mul_eq_zero.mp (show (p.field.eval (s 0)).1*(s 0).2=0 by linarith only [he])).resolve_right (h.upper _ h₀).ne'
  have hw:=h.orientation
  have hi:s 0=J.sec β:=h.start.self_of_nhds
  rw [Maps.normal,hb,original,←hi,FourCycles.wedge,hX,hY h₀] at hw
  simp at hw
end Wall
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
