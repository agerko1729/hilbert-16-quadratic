import AscendDuneCourseCarry261
import AscendDuneCourseLocal261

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
namespace Course
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open Bautin.Sky (Lee)
open Bautin.Sky.Pull (edited recoil)
variable {u:Flight p} {d:Base} {a r:ℝ} {g:ℝ→Params}

local notation "I" => Ioo (0:ℝ) 1
theorem Path.velocity (h:Path p g) (ht:t∈I):
    (course p (t,y)).2=(speed p t)⁻¹*transport (g t) y:=by
  have he:=ht.1
  simp only [course,speed,transport,h.atA]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

theorem Path.stored (h:Path p g) (hp:Sun p) (hg:p.θ<0) (ht:t∈I) (hy:y<t)
    (hh:y<0 ∨ p.q*t<(1+p.q)*y) {z:ℝ→Plane}
    (hz:z t=(t,y)) (hd:∀ᶠu in 𝓝 t,HasDerivAt z (course p (z u)) u)
    (hb:∀ᶠu in 𝓝[<] t,0<(g (z u).1).R (z u).2 ∧ κ (g (z u).1)≤0) :
    0<(g t).R y:=by
  let T:=fun u=>(z u).1
  let Y:=fun u=>(z u).2
  let v:=fun u=>(g (T u)).R (Y u)
  let b:=fun u=>(speed p (T u))⁻¹*coeff (g (T u)) (Y u)
  have he:T t=t:=congrArg Prod.fst hz
  have hu:Y t=y:=congrArg Prod.snd hz
  have hT:ContinuousAt T t:=hd.self_of_nhds.continuousAt.fst
  have hY:ContinuousAt Y t:=hd.self_of_nhds.continuousAt.snd
  have hf:∀ᶠu in 𝓝 t,Y u<0 ∨ p.q*T u<(1+p.q)*Y u:=by
    rcases hh with hh|hh
    · exact (hY.eventually_mem (Iio_mem_nhds (hu.trans_lt hh))).mono fun _ h=>.inl h
    exact ((continuousAt_const.mul hT).eventually_lt (continuousAt_const.mul hY)
      (show p.q*T t<(1+p.q)*Y t by rwa [he,hu])).mono fun _ h=>.inr h
  have ha:∀ᶠu in 𝓝 t, ∃d,HasDerivAt v d u ∧ (κ (g (T u))≤0 → b u*v u≤d):=by
    filter_upwards [hd,hT.eventually_mem (he.symm ▸ isOpen_Ioo.mem_nhds ht),
      hY.eventually_lt hT (by rwa [he,hu]),hf] with u hd hI hv hf
    have hs:=h.sun hp hI.1
    have hw:=h.tracks _ hI
    have hv':Y u<(g (T u)).A:=by rwa [h.atA]
    have hn:Y u≠0:=by
      rcases hf with hf|hf
      · exact hf.ne
      exact (pos_of_mul_pos_right ((mul_pos hp.left hI.1).trans hf) (add_pos zero_lt_one hp.left).le).ne'
    have hy':HasDerivAt Y ((speed p (T u))⁻¹*transport (g (T u)) (Y u)) u:=by
      rw [←h.velocity hI];exact hd.snd
    refine ⟨_,rate hw (hs.large ((h.angle _).trans_lt hg)) hd.fst hy' hn hv',fun hk=>?_⟩
    have hh:=impulse hs hk hv' (by rwa [h.q,h.atA])
    dsimp only [b,v]
    linarith only [mul_nonneg hw.pos.le hh]
  have hB:ContinuousAt b t:=by
    have h₁:ContinuousAt (fun u=>speed p (T u)) t:=(speed_C p ht).comp_of_eq hT he
    have h₂:speed p (T t)≠0:=by rw [he];exact (speed_pos hp ht).ne'
    have h₃:Y t-T t≠0:=by rw [he,hu];exact sub_ne_zero.mpr hy.ne
    have h₄:0<T t:=he.trans_gt ht.1
    simp only [b,coeff,Params.k,h.q,h.atA]
    fun_prop (disch:=positivity)
  have hv:0<v t:=by
    apply Course.stored ha.self_of_nhds.choose_spec.1.continuousAt hB
    filter_upwards [ha.filter_mono nhdsWithin_le_nhds,hb] with u hu hv
    exact ⟨hv.1,hu.choose,hu.choose_spec.1,hu.choose_spec.2 hv.2⟩
  simpa only [v,he,hu] using hv
end Course
end Chambers.Ascend.Dune
