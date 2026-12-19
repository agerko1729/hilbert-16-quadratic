import AscendDuneArchWind261
import AscendDuneCourseWeakRate261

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

def flow (g:ℝ→Params) (speed:ℝ→ℝ) (z:Plane):Plane:=(1,speed z.1*transport (g z.1) z.2)
theorem motion (hp:Sun (g t)) (ha:ContDiffAt ℝ 1 (fun t=>(g t).A) t)
    (hs:ContDiffAt ℝ 1 speed t) (hy:y<(g t).A):
    ∃z:ℝ→Plane,z t=(t,y) ∧ ∀ᶠu in 𝓝 t,HasDerivAt z (flow g speed (z u)) u:=by
  have hh:ContDiffAt ℝ 1 (flow g speed) (t,y):=by
    have hv:=sub_pos.mpr hy
    have hp:=hp.pos
    have hd:ContDiffAt ℝ 1 (fun z:Plane=>(g z.1).A) (t,y):=ha.comp (f:=fun z:Plane=>z.1) (t,y) contDiffAt_fst
    have he:ContDiffAt ℝ 1 (fun z:Plane=>speed z.1) (t,y):=hs.comp (t,y) contDiffAt_fst
    unfold flow transport;fun_prop (disch:=positivity)
  obtain ⟨r,hr,ε,hε,h⟩:=hh.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt t
  obtain ⟨z,he,hd⟩:=h (t,y) (Metric.mem_closedBall_self hr.le)
  exact ⟨z,he,(show ∀ᶠu in 𝓝 t,u∈Ioo (t-ε) (t+ε) from Ioo_mem_nhds (by linarith) (by linarith)).mono hd⟩

structure Local (g:ℝ→Params) (speed:ℝ→ℝ) (d:ℝ→Base) (t:ℝ):Prop where
  sun:Sun (g t)
  track:Track g (d t) (speed t) t
  k:(d t).1=(V (g t)).1
  level:Ascend.ceiling (g t) (g t).A (g t).e=(g t).j
  smooth:ContDiffAt ℝ 1 (fun t=>(g t).A) t
  rate:ContDiffAt ℝ 1 speed t

theorem Local.hold (h:Local g speed d t) (hy:y≠0) (ha:y<(g t).A)
    (hh:∀ᶠz:Plane in 𝓝 (t,y),z.1<t → 0<(g z.1).R z.2 ∧ 0≤power (g z.1) (d z.1) z.2 ∧ Local g speed d z.1):
    0<(g t).R y:=by
  obtain ⟨z,hz,hd⟩:=motion h.sun h.smooth h.rate ha
  let T:=fun u=>(z u).1
  let Y:=fun u=>(z u).2
  let v:=fun u=>(g (T u)).R (Y u)
  let b:=fun u=>speed (T u)*coeff (g (T u)) (Y u)
  have he:T t=t:=congrArg Prod.fst hz
  have hu:Y t=y:=congrArg Prod.snd hz
  have hT:HasDerivAt T 1 t:=hd.self_of_nhds.fst
  have hY:ContinuousAt Y t:=hd.self_of_nhds.continuousAt.snd
  have hA:ContinuousAt (fun u=>(g (T u)).A) t:=h.smooth.continuousAt.comp_of_eq hT.continuousAt he
  have hn:Y t<(g (T t)).A:=by rwa [he,hu]
  have hm (u:ℝ) (hd:HasDerivAt z (flow g speed (z u)) u) (hy:Y u≠0) (ha:Y u<(g (T u)).A)
      (hw:Local g speed d (T u)):HasDerivAt v (b u*v u+speed (T u)*power (g (T u)) (d (T u)) (Y u)) u:=by
    apply (Course.weak_rate hw.track hw.sun hw.level hw.k hd.fst hd.snd hy ha).congr_deriv
    unfold b v;ring
  have hv:ContinuousAt v t:=(hm t hd.self_of_nhds (hu.trans_ne hy) hn (by rwa [he])).continuousAt
  have hB:ContinuousAt b t:=by
    have h₁:ContinuousAt (fun u=>speed (T u)) t:=h.rate.continuousAt.comp_of_eq hT.continuousAt he
    have h₃:=sub_ne_zero.mpr hn.ne
    have h₄:0<(g (T t)).A:=by rw [he];exact h.sun.pos
    have h₅:(Y t-(g (T t)).A)^2*(1+(g (T t)).A)≠0:=mul_ne_zero (pow_ne_zero _ h₃) (add_pos zero_lt_one h₄).ne'
    simp only [b,coeff,Params.k,h.track.q]
    let a:=fun u=>(g (T u)).A
    have h₆:ContinuousAt a t:=hA
    let q:=(g t).q
    have hN:ContinuousAt (fun u=> -(2*(1-q)*a u^2+(2*q-3)*a u*Y u-2*q*a u+(1+2*q)*Y u+2*Y u^2)) t:=by fun_prop
    have hD:ContinuousAt (fun u=>(Y u-a u)^2*(1+a u)) t:=by fun_prop
    exact h₁.mul (hN.div hD h₅)
  have hX:∀ᶠr in 𝓝[<] t,T r<t:=(Course.precedes (hT.sub_const t) zero_lt_one (by simp [he])).mono
    fun _ he=>sub_neg.mp he
  have h₁:Tendsto z (𝓝[<] t) (𝓝 (t,y)):=hz ▸ hd.self_of_nhds.continuousAt.mono_left nhdsWithin_le_nhds
  have hx:0<v t:=by
    apply Course.stored hv hB
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds,hX,h₁.eventually hh,
      (hY.eventually_ne (hu.trans_ne hy)).filter_mono nhdsWithin_le_nhds,
      (hY.eventually_lt hA hn).filter_mono nhdsWithin_le_nhds] with u hd hu hk hy ha
    obtain ⟨hv,hb,hh⟩:=hk hu
    exact ⟨hv,_,hm _ hd hy ha hh,le_add_of_nonneg_right (mul_nonneg hh.track.pos.le hb)⟩
  simpa only [v,hu,he] using hx
end Arch
end Chambers.Ascend.Dune
