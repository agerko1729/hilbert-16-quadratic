import LagunaBreath261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
open Sheet (Steps out cout)
variable {a:Sheet} {A:Matrix2}
def Hum (f:Coeff):=∀ᶠ g in 𝓝 f,g∈Hopf.plus → ∃G,(field g).PeriodicOrbit G
theorem Breath.rings (h:Breath (a.F 0)) (hp:a.Plateau):∀ᶠ g in 𝓝 (a.F 0),g∈Hopf.plus → ∃z,Down g z:=by
  obtain ⟨z,hw,hd⟩:=h
  have hc:ContinuousAt (fun g:Coeff=>D (g,z)) (a.F 0):=
    (regular (hw.2 z ⟨hw.1,le_rfl⟩) (a.mark _).1).1.continuousAt.comp (f:=fun g:Coeff=>(g,z))
      (x:=a.F 0) (continuousAt_id.prodMk continuousAt_const)
  have he:Continuous (fun g:Coeff=>tr g 0 ^ 2 - 4*det g 0):=by unfold tr det;fun_prop
  have hu:tr (a.F 0) 0 ^ 2 - 4*det (a.F 0) 0<0:=by rw [(a.mark 0).2.1,(a.mark 0).2.2];linarith only [hp.pos]
  filter_upwards [hw.near hp,hc.eventually_lt_const hd,he.continuousAt.eventually_lt_const hu] with g hw hd hu hg
  have hw:=hw hg.1
  have hb:(0:Plane)∈(field g).good:=by
    refine ⟨(field_eval _ _).trans hg.1,?_⟩
    rw [field_trace,field_det];exact sub_neg.mp hu
  have hv:=FourCycles.Confinement.source_sign hb (by rw [field_trace];exact hg.2)
  obtain ⟨y,hy,hv⟩:=((show ∀ᶠ y in 𝓝[>] (0:ℝ),y∈Ioo 0 z from Ioo_mem_nhdsGT hw.1).and (hv.filter_mono nhdsWithin_le_nhds)).exists
  exact cut hg.1 hy.2 (hv (hw.2 _ ⟨hy.1,hy.2.le⟩)).le hd.le (fun _ ht=>hw.2 _ ⟨hy.1.trans_le ht.1,ht.2⟩)
theorem Breath.hums (h:Breath (a.F 0)) (hp:a.Plateau):Hum (a.F 0):=by
  filter_upwards [h.rings hp] with g hg he
  obtain ⟨z,h⟩:=hg he
  obtain ⟨G,hG,_⟩:=h.1.orbit he.1
  exact ⟨G,hG⟩
theorem Hum.pull (h:Hum g) (hp:Chambers.Affine.Pushes A 0 (s • f) g) (hs:0<s):Hum f:=by
  let L:=fun f:Coeff=>change A 0 (s • f)
  have hc:Continuous L:=change_cont continuous_const continuous_const (by fun_prop) (fun _=>hp.nonsingular)
  have he:L f=g:=(change_spec _ _ _ hp.nonsingular).unique hp
  have hg:Tendsto L (𝓝 f) (𝓝 g):=he ▸ hc.tendsto f
  filter_upwards [hg.eventually h] with k hk hz
  have ha:Chambers.Affine.Pushes A 0 (s • k) (L k):=change_spec _ _ _ hp.nonsingular
  have ht:=ha.eigenvalues 0
  simp only [act_zero,add_zero,smul_tr] at ht
  obtain ⟨G,hG⟩:=hk ⟨by simpa [act_zero] using Lagoon.forward ha hz.1,(mul_pos hs hz.2).trans_eq ht.1.symm⟩
  exact ⟨_,(Lagoon.inv_push ha hs.ne').conjugacy.periodic ((clockChange _ _ (inv_pos.mpr hs).ne').periodic hG)⟩
end Hit
namespace Sheet
open Node.Elliptic (Trap)
variable {a:Sheet}
theorem Plateau.breath (h:a.Plateau) (hf:∃ᶠ b in 𝓝 a,b.Coal f) (ho:(field f).cycles.encard=1):Hit.Breath (a.F 0):=by
  have hc:Continuous (fun b:Sheet=>(b,(0:ℝ))):=continuous_id.prodMk continuous_const
  exact Hit.breath h (isClosed_closure.mem_of_frequently_of_tendsto (hf.mono fun _ h=>h.solo ho) (hc.tendsto a))
theorem Side.breathe (h:a.Side) (hf:Hit.Breath (a.F 0)):Trap (a.F 0):=by
  have hi:=h.good
  have hc:Tendsto a.F (𝓝[>] (0:ℝ)) (𝓝 (a.F 0)):=(a.continuous.tendsto _).mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht,hr⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 a.cap from Ioo_mem_nhdsGT hi.size).and
    (hc.eventually (hf.rings (hi.plateau h.split)))).exists
  exact hi.trap_of_seen ((Hit.seen hi ht).mpr (hr ⟨(a.mark _).1,ht.1.trans_eq (a.mark _).2.1.symm⟩))
end Sheet
end Chambers.Sct.Inlet
