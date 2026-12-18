import WithOuter261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open FourCycles.Confinement (LyapOrder ZeroTrace freq)
open FourCycles.Focus.General (D4 D6 D8 F4 F6 F8 mode order)
open FourCycles.Confinement.Hopf (localNest)
open Chambers.Affine
variable {f : Coeff} {p : Plane} {s : ℝ} {n : ℕ}

theorem WithOuter.splitting (hc : WithOuter f p) (h : Steps s (n+1) (f,p)) :
    ∃ᶠ w in 𝓝 (f,p), Steps s 0 w ∧ w.1 ∈ U ∧ sizes w.1 w.2 = (↑(n+2),↑(n+1)) ∧
    ∃ q, sizes w.1 q=(↑(n+2),1) := by
  have h' := h
  obtain ⟨hz,ht,P,_,_⟩ := h'
  obtain ⟨R,hR,hup⟩ := upper P ht hz
  have hh := (good_infinity_persists hc.infinite).and
    (Limit.simple_no_circuit hc.simple hc.infinite hc.nocircuit)
  have tall := (hup.and (hc.capture hR)).and
    (hc.near_finite.and ((continuous_fst.tendsto (f,p)).eventually hh))
  have hneg : ∀ᶠ w : Mark in 𝓝 (f,p), w.2.2 < 0 :=
    continuous_snd.snd.continuousAt.eventually_lt_const hc.low
  refine ((h.splitting hR).and_eventually (tall.and hneg)).mono ?_
  rintro w ⟨⟨he,hlo⟩,⟨⟨hu,⟨J,hJ,hyp,hpos,hcap⟩⟩,hfinite,hinf,hci⟩,hwn⟩
  have ha : (small w.1 w.2 R).encard ≤ (↑(n+1):ℕ∞) := by
    simpa only [show 2*(n+1)/2 = n+1 by omega] using hu he.1
  have hs : localNest (field w.1) w.2 R ⊆ small w.1 w.2 R :=
    fun _ h => ⟨h.1.1.1.1,h.2⟩
  have hsubs := (Set.finite_of_encard_le_coe ha).eq_of_subset_of_encard_le' hs (ha.trans hlo)
  have hors (G) (hp : (field w.1).PeriodicOrbit G) :
      G=J ∨ G ∈ (field w.1).hyperbolicNest w.2 :=
    (hcap G hp).imp_right fun hg => (hsubs.symm.subset hg).1
  have hyp' (G) (hp : (field w.1).PeriodicOrbit G) : (field w.1).hyperbolic G := by
    rcases hors G hp with rfl|hh
    · exact hyp
    exact hh.2
  have hm : w.1 ∈ U := by
    apply (regular_iff _).mpr
    rintro (h|h|h|h)
    · exact hfinite he.1 (left_ne_zero_of_mul he.2.ne') h
    · exact hinf h
    · exact Capture.nonneutral_of_hyperbolic hyp' h
    · exact hci h
  have hout : J ∉ (field w.1).nest w.2 := by
    intro h
    obtain ⟨z,hz,hn,⟨T,hT,hp⟩,he⟩ := hJ.1
    let L : FourCycles.Loop (field w.1) := ⟨z,hz,hn,T,hT,hp⟩
    have hc : FourCycles.Surrounds (range L.z) w.2 := he.symm ▸ h.2.2
    obtain ⟨t,ht⟩ := (FourCycles.Perko.Chart.frame.surrounds_level hc).1
    simp only [FourCycles.Perko.Chart.height] at ht
    exact (ht.trans hwn).not_gt (hpos (he.subset (mem_range_self t)))
  have hn : (field w.1).nest w.2 ⊆ small w.1 w.2 R :=
    fun G hG => (hcap G hG.1.1).resolve_left fun hx => hout (hx ▸ hG)
  have hp : ((field w.1).nest w.2).encard = ↑(n+1) :=
    le_antisymm ((encard_mono hn).trans ha) (hlo.trans (encard_mono (fun _ h => h.1.1)))
  have hset : (field w.1).cycles = insert J ((field w.1).nest w.2) := by
    ext G
    constructor
    · exact fun hh => (hors _ hh.1).imp_right fun h' => h'.1
    rintro (rfl|hh)
    · exact hJ
    exact hh.1
  have ht : (field w.1).cycles.encard = ↑(n+2) := by
    rw [hset,Set.encard_insert_of_notMem hout,hp,show n+2=(n+1)+1 by omega]
    simp
  obtain ⟨q,_,hq⟩ := (FourCycles.disk_marks (field w.1)).cover hJ
  have hu : q ≠ w.2 := fun he => hout (he ▸ hq)
  have hsingle : (field w.1).nest q = {J} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr hq)
    intro G hh
    rcases hors G hh.1.1 with he|he
    · exact he
    exact (Set.disjoint_left.mp ((FourCycles.disk_marks _).disjoint hu) hh he.1).elim
  refine ⟨he,hm,Prod.ext ht hp,q,Prod.ext ht ?_⟩
  change ((field w.1).nest q).encard = _
  rw [hsingle,encard_singleton]

end Chambers.Hopf
