import AscendDuneMesaPress261
import AscendDuneBraidFence261
import AscendDuneSplashShade261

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
open Course (pace Lift precedes)
open Bautin.Sky (Lee)
open Loom.Boom.Splash
open Loom (scene)
local notation "delP"=>Loom.Boom.Splash.delta
open Braid (Pin)
variable {g:ℝ→Params} {d:Base} {r k:ℝ}
theorem trend (h:Travel g d k a t) {u:Flight (g t)} (l:Lift u)
    {r:ℝ} (hr:0<r) (he:∀y,0<y→ k*y^2+l.act d y≤-r*(1+y)^2):
    ∀ᶠx in 𝓝[<] t,∀y,0<y→0<l.load (g x) (pace g d t x) y:=by
  let c:=pace g d t
  have hc:HasDerivAt c a t:=h.hold.paceD
  have h₀:c t=0:=Course.pace_same ..
  have hC:HasDerivAt (fun x=>-((g x).C-(g t).C-c x*k)+c x*r) (a*r) t:=by
    apply (((h.C.sub_const _).fun_sub (hc.mul_const _)).neg.fun_add (hc.mul_const _)).congr_deriv;ring
  obtain ⟨B,hB⟩:=l.bounded
  obtain ⟨M,_,hM⟩:=Bautin.Sky.Pull.remainder (g t) d B
  filter_upwards [h.hold.press hr M (-1),precedes hC (mul_pos h.hold.pos hr) (by simp [h₀])] with x hx hC y hy
  change c x<0 ∧ (-1)*((g x).e-(g t).e-c x*d.2.1)+c x*r<0 ∧
    (-1)*((g x).j-(g t).j-c x*d.2.2)+c x*r+c x^2*M<0 at hx
  have hP:=l.press (c:=frozen g t x) (d:=d) (x:=c x) (h.hold.q x) rfl (h.hold.height x) hy
  rw [changed l]
  change 0<_+l.load (frozen g t x) (c x) y
  rw [hP]
  simp only [frozen]
  have hR:=hM _ _ _ hy (hB y hy).1 (hB y hy).2
  linarith only [mul_neg_of_neg_of_pos hx.2.1 hy,hx.2.2,
    mul_neg_of_neg_of_pos hC (sq_pos_of_pos hy),mul_nonpos_of_nonpos_of_nonneg hx.1.le (mul_nonneg hr.le hy.le),
    mul_le_mul_of_nonneg_left hR (sq_nonneg (c x)),mul_le_mul_of_nonpos_left (he _ hy) hx.1.le]

theorem sharp {u:Flight p} (h:Sun p) (w:Good p) (hy:0<m.2) (he:p.field.eval m=0) (l:Lift u) (d:Base):
    ∀ᶠz in 𝓝 (codeP p),∀m,Still (param z) m → Pure (model (param z)) →
      0<Flight.run (param z) (l.left (delP p (param z) d) m.2) m.2:=by
  obtain ⟨a⟩:=scene h hy he ((determinant ..).trans_gt (w.pure _ ((evalu ..).symm.trans he)))
  have hy:0<(a.mark (codeP p)).2:=by rw [a.point];exact hy
  let J:=fun z=>Flight.run (param z) (l.left (delP p (param z) d) (a.mark z).2) (a.mark z).2
  have hr:ContinuousAt J (codeP p):=by
    have hc:=a.smooth.continuousAt.snd
    have hD:Continuous (fun z=>delP p (param z) d):=by unfold Loom.Boom.Splash.delta Shelf.form;fun_prop
    have hm:ContinuousAt (fun z=>l.left (delP p (param z) d) (a.mark z).2) (codeP p):=
      ((u.tangent_rate hy).continuousAt.comp (f:=fun z=>(a.mark z).2) hc).add
        (hD.continuousAt.mul ((l.slope _ hy).continuousAt.comp (f:=fun z=>(a.mark z).2) hc))
    have he:Continuous (fun z=>(param z).q):=continuous_fst.fst
    have ha:Continuous (fun z=>(param z).A):=continuous_snd.fst
    have hq:0<(param (codeP p)).q:=h.left
    unfold J Flight.run off Bautin.Sky.dip Bautin.Sky.g
    fun_prop (disch:=positivity)
  have hb:0<J (codeP p):=by simpa [J,Loom.Boom.Splash.delta,Lift.left,Bautin.Sky.Pull.edited] using u.run_pos hy
  filter_upwards [a.solved,a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds hy),hr.eventually_mem (Ioi_mem_nhds hb)]
    with v hv hv' ht m hw hh
  rw [hw.toSun.upper_eq hh hv' hv hw.upper hw.zero]
  exact ht


theorem above (h:Travel g d k a t) {u:Flight (g t)} (l:Lift u) (hy:0<m.2)
    (he:(g t).field.eval m=0) (hp:Good (g t)):
    ∀ᶠx in 𝓝 t,∀m:Plane,Still (g x) m →
      0<Flight.run (g x) (l.left (Course.pace g d t x) m.2) m.2:=by
  filter_upwards [h.code.eventually (sharp hp.toSun hp hy he l d)] with x hx m w
  rw [Shelf.recover] at hx
  exact hx _ w w.pure
theorem avoid (h:Travel g d k a t) {u:Bautin.Sky.Flight (g t)} (l:Lift u) (hp:Good (g t))
    (hr:0<r) (he:∀y,0<y → k*y^2+l.act d y≤-r*(1+y)^2)
    (hh:∃ᶠx in 𝓝[<] t,∃m y,Pin f (g x) m y):False:=by
  obtain ⟨m,hz,hy⟩:=hp.toSun.forward
  obtain ⟨x,⟨m,y,hw⟩,hx,hh⟩:=(hh.and_eventually ((trend h l hr he).and
    ((above h l hy hz hp).filter_mono nhdsWithin_le_nhds))).exists
  let w:Still (g x) m:=⟨hw.toGood,hw.safe,hw.edge.zero,hw.edge.pos⟩
  obtain ⟨v,hv⟩:=l.lee w.toSun (h.hold.q x) (fun y hy=>by linarith only [hx y hy])
  let B:=w.toSun.bay w.pure w.upper w.zero
  have hf:=Limit.simple_finite_fixed (fun a ha=>(w.pure a ha).ne') w.toSun.infinity
  apply hw.fence B hf v
  apply (B.lip_at _ 0).mp
  rw [show FourCycles.launch m 0=m by simp [FourCycles.launch]]
  refine ⟨w.upper,?_⟩
  rw [Lee.span_run,←evalu,w.zero,Prod.snd_zero,sub_zero,hv]
  exact hh _ w



end Mesa

end Chambers.Ascend.Dune
