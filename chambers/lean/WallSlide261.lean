import WallCarry261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall
variable {f:Coeff} {A:SetPoint} {v:Vec}
abbrev Trip:=SetPoint×Vec×ℝ
theorem slide (h:Stop f A.1 A.2) (he:A.1.first<0) (hv:pulseGood A.1 (drift A v 0)):
    ∀ᶠ w:Trip in 𝓝 (A,v,0), w.1∈riders f → 0<w.2.2 →
      Rich.Box (send w.1 w.2.1 w.2.2).1 (send w.1 w.2.1 w.2.2).2 ∧
      crossing (send w.1 w.2.1 w.2.2).1:=by
  have hc:Continuous (fun w:Trip=>(w.1.1,drift w.1 w.2.1 w.2.2,w.2.2)):=
    continuous_fst.fst.prodMk (cdrift.prodMk continuous_snd.snd)
  have hg:=((hc.tendsto (A,v,0)).eventually ((h.air he).pressure hv))
  have hs:Tendsto (fun w:Trip=>send w.1 w.2.1 w.2.2) (𝓝 (A,v,0)) (𝓝 A):=by
    simpa only [send_zero] using csend.tendsto (A,v,0)
  have hp:=hs.eventually (h.near_tract.and (cfirst.continuousAt.eventually_lt_const he))
  filter_upwards [hg,hp] with w hg hh hw ht
  obtain ⟨hk,hu⟩:=laws w.1 w.2.1 w.2.2
  have hT:=hh.1 (hk.trans hw.2.root) (hu.symm ▸ hw.2.surplus)
  exact ⟨⟨hT.pos,hT.time,hh.2,hT.root,hT.surplus,hT.width,hT.axis,hT.active,hT.amplitude,hT.other,hT.disc⟩,
    hg ht hw.1.1 hw.1.2.1⟩
theorem drift_path (h:Stop f A.1 A.2) (he:A.1.first<0) (hv:pulseGood A.1 (drift A v 0)):
    ∀ᶠ w:Trip in 𝓝 (A,v,0), w.1∈riders f → 0<w.2.2 → send w.1 w.2.1 w.2.2∈riders f:=by
  have hs:=slide h he hv
  obtain ⟨J,hJ,K,hK,hJK⟩:=mem_nhds_prod_iff.mp hs
  obtain ⟨B,hB,I,hI,hBI⟩:=mem_nhds_prod_iff.mp hK
  obtain ⟨a,b,⟨ha,hb⟩,hsub⟩:=mem_nhds_iff_exists_Ioo_subset.mp hI
  filter_upwards [(continuous_fst.tendsto (A,v,(0:ℝ))).eventually hJ,
    (continuous_snd.fst.tendsto (A,v,(0:ℝ))).eventually hB,
    (continuous_snd.snd.tendsto (A,v,(0:ℝ))).eventually (eventually_lt_nhds hb)] with w hw₁ hw₂ hw₃ hw ht
  have hh (s:ℝ) (hx:s∈Ioc 0 w.2.2):=hJK (show (w.1,w.2.1,s)∈J×ˢK from
    ⟨hw₁,hBI ⟨hw₂,hsub ⟨ha.trans hx.1,hx.2.trans_lt hw₃⟩⟩⟩) hw hx.1
  let L:=fun s=>(send w.1 w.2.1 s).1
  have hl:Continuous L:=csend.fst.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hm:Node.Elliptic.Related f (model (L 0)):=by unfold L;rw [send_zero];exact hw.1.2.2
  exact ⟨travel_on (L:=L) (t:=w.2.2) hl.continuousOn ht hm (fun s hx=>⟨⟨_,(hh s hx).1⟩,(hh s hx).2⟩),
    (hh _ ⟨ht,le_rfl⟩).1⟩
theorem drift_edge (h:Stop f A.1 A.2) (he:A.1.first<0) (hv:pulseGood A.1 (drift A v 0)):
    ∀ᶠ w:Vec×ℝ in 𝓝 (v,0),0<w.2 → Edge f (send A w.1 w.2):=by
  obtain ⟨J,hJ,K,hK,hJK⟩:=mem_nhds_prod_iff.mp (drift_path h he hv)
  filter_upwards [hK] with w hw ht
  have hc:Continuous (fun B:SetPoint=>send B w.1 w.2):=csend.comp (continuous_id.prodMk continuous_const)
  have hh:∃ᶠB in 𝓝 A,B∈riders f:=mem_closure_iff_frequently.mp h.edge
  apply mem_closure_iff_frequently.mpr
  apply (hc.tendsto A).frequently
  exact (hh.and_eventually hJ).mono fun B hB=>hJK (show (B,w)∈J×ˢK from ⟨hB.2,hw⟩) hB.1 ht
end Chambers.Sct.Hold.Wall