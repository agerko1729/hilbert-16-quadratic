import HoldStart261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Wheel Cut
open Node.Elliptic (Related)
variable {f:Coeff} {P Q F:Base} {B:Plane} {t l:ℝ}
def model (P:Base):=reverse P.W
theorem cmodel:Continuous model:=reverse_cont.comp Base.contW
def field_test (k:Coeff):=vel k 0=0 ∧ tr k 0=0 ∧ ¬badInfinity k ∧ Node.Elliptic.Traced k
theorem crossing.test (h:crossing P) (hp:Rich.pool P):field_test (model P):=by
  obtain ⟨r,hr⟩:=hp
  have ha:=apex hr
  exact ⟨ha.rotor.base,ha.trace,ha.inf,ha.traced (h.1 hr.outer.angle.1 hr.outer.simple)⟩
theorem travel_on {L:ℝ→Base} (hl:ContinuousOn L (Icc 0 t)) (ht:0<t) (h:Related f (model (L 0)))
    (he:∀s∈Ioc 0 t,Rich.pool (L s) ∧ crossing (L s)):state f (L t):=by
  have hv:ContinuousOn (model ∘ L) (Icc 0 t):=cmodel.comp_continuousOn hl
  have hw:Icc (0:ℝ) t∈𝓝[>] (0:ℝ):=mem_of_superset (Ioo_mem_nhdsGT ht) Ioo_subset_Icc_self
  have hc:Tendsto (model ∘ L) (𝓝[>] (0:ℝ)) (𝓝 (model (L 0))):=
    (hv 0 ⟨le_rfl,ht.le⟩).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hw))
  obtain ⟨s,hs,hq⟩:=((show ∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioo 0 t from Ioo_mem_nhdsGT ht).and (hc.eventually h.near)).exists
  have hm:∀k∈(model ∘ L) '' (Ioc 0 t),field_test k:=by
    rintro _ ⟨x,hx,rfl⟩;exact (he x hx).2.test (he x hx).1
  have hu:=he t ⟨ht,le_rfl⟩
  exact ⟨hu.1,hu.2.2,hq.wall (isPreconnected_Ioc.image _ (hv.mono Ioc_subset_Icc_self))
    hm ⟨s,⟨hs.1,hs.2.le⟩,rfl⟩ ⟨t,⟨ht,le_rfl⟩,rfl⟩⟩
theorem shorten (J:Base×Base×ℝ→Prop) (hh:∀ᶠ w in 𝓝 (P,F,0), J w):
    ∀ᶠ w:Base×Base×ℝ in 𝓝 (P,F,0), ∀s∈Ioc 0 w.2.2,J (w.1,w.2.1,s):=by
  rw [nhds_prod_eq] at hh
  obtain ⟨C,hC,D,hD,hCD⟩:=eventually_prod_iff.mp hh
  rw [nhds_prod_eq] at hD
  obtain ⟨A,hA,T,hT,hAT⟩:=eventually_prod_iff.mp hD
  obtain ⟨δ,hδ,ht⟩:=Metric.mem_nhds_iff.mp hT
  filter_upwards [(continuous_fst.tendsto (P,F,(0:ℝ))).eventually hC,
    (continuous_snd.fst.tendsto (P,F,(0:ℝ))).eventually hA,
    (continuous_snd.snd.tendsto (P,F,(0:ℝ))).eventually (eventually_lt_nhds hδ)] with w hw ha hb s hh
  have hv:s∈Metric.ball 0 δ:=by rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hh.1];exact hh.2.trans_lt hb
  exact hCD hw (hAT ha (ht hv))
theorem Air.slides (h:Air P) (he:Pass P B l):
    ∀ᶠ w:Base×Base×ℝ in 𝓝 (P,E B,0),Rich.pool w.1 → ¬FreeWall w.1 →
    ∀s∈Ioc 0 w.2.2,crossing (w.1+s • w.2.1):=by
  filter_upwards [shorten _ (h.capture he)] with w hw hp hb s hs
  exact hw s hs hs.1 hp hb
theorem road {H:Base} (hy:0<t) (hs:state f P)
    (hp:∀s∈Ioc 0 t,Rich.pool (P+s • H)) (hh:∀s∈Ioc 0 t,crossing (P+s • H)) :
    state f (P+t • H) := by
  let L:=fun t:ℝ=>P+t • H
  have hl:Continuous L:=by unfold L;fun_prop
  have hz:L 0=P:=by simp [L]
  have hr: Related f (model (L 0)):=by rw [hz];exact hs.2.2
  exact travel_on (t:=t) (L:=L) hl.continuousOn hy hr (fun s hx=>⟨hp s hx,hh s hx⟩)
theorem Air.roll (h:Air P) (he:Pass P B l):
    ∀ᶠ w:Base×Base×ℝ in 𝓝 (P,E B,0),0<w.2.2 → state f w.1 →
      (∀s∈Ioc 0 w.2.2,Rich.pool (w.1+s • w.2.1)) → state f (w.1+w.2.2 • w.2.1):=by
  filter_upwards [h.slides he] with w hw ht hs hp
  exact road ht hs hp (hw hs.1 hs.2.1)
end Chambers.Sct.Hold