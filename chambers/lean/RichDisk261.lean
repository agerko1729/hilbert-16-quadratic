import SctJetPast261
import SingleReduce261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift
namespace Deform
variable {L : Deform} {f g k : Coeff} {K H : Set Plane} {d : ℝ}
theorem push_any (h : Guard g K) (hr : Rotor f) (b : Guard k H) (he : L.exits f g K) (hp : L.pushes f K) (hi : Enters f k H)
    (hf : (zeros f).Finite) {q : Plane} (hm : L.R q ∈ inner K) (ho : q ∉ inner H) (ha : 0 < spin f q) :
    ∃ G, (field f).PeriodicOrbit G ∧ G ⊆ (inner H)ᶜ := by
  let S := (L.disk K ∩ (inner H)ᶜ) ∩ {p | 0 ≤ spin f p}
  have hs : Box f S := ⟨hr,((L.proper _ h.compact_inner).inter_right (inner_open b.finiteSize.isClosed).isClosed_compl).inter_right
    (isClosed_le continuous_const (spin_cont f)),fun _ hx he =>
      hx.1.2 ((hp.sole hx.1.1 he).symm ▸ b.origin),fun _ h => h.2⟩
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk q)
  have hw : 0 < (z 0).2 := by rw [hz];exact up_pos _
  have hh : affine (z 0)=q := by rw [hz,affine_up]
  have hn : Chambers.compact f (z 0) ≠ 0 := fun he => spin_move ha (hh ▸ (finite_zero hw.ne' he).2)
  have hT := hz'.trajectory hn
  have hk (t : ℝ) (ht : t≤0) := subset_closure (he.run h hT hw (hh.symm ▸ hm) ht)
  have hu (t : ℝ) (ht : t≤0) : affine (z t) ∈ S := by
    refine ⟨⟨hk t ht,fun he => ho ?_⟩,(hp.speed hr hT hw (hh.symm ▸ ha) hk ht).le⟩
    rw [←hh]
    exact b.run_enter hr hT hi (hT.height_pos hw t) he ht
  obtain ⟨G,hg,hG⟩ := hs.backward hf hT hw hu
  exact ⟨G,hg,fun _ hx => (hG hx).1.2⟩


theorem outside.pair (h : L.outside f g K d) (hg : Guard g K) (hd : 0<d)
    (hf : Guard (bias f (2*d)) H) (he : RegularRim (bias f (2*d)) H) (hs : H ⊆ L.R ⁻¹' inner K)
    (hr : Rotor f) (ht : 0<tr (bias f d) 0) (hv : 0<det (bias f d) 0) (hl : (zeros (bias f d)).Finite) :
    ¬{G | (field (bias f d)).PeriodicOrbit G}.Subsingleton := by
  have hi : Out (bias f (2*d)) (bias f d) H := by
    intro p _
    refine ⟨d,hd,?_⟩
    rw [bias_vel,bias_vel,add_assoc,←add_smul,two_mul]
  have hs' := hr.biased d
  have hu := hi.enters hf he
  obtain ⟨G,hG,hG',ha⟩ := hf.pull_orbit hs' hu (hi.pull hf he) ht hv hl
  obtain ⟨r,_,hp⟩ := hf.point (show ((1,0):Plane)≠0 by simp)
  have hx : 0 < spin (bias f d) (r • (1,0)) := by
    rw [bias_spin,←bias_spin f (2*d)]
    exact (hf.moving hp).resolve_right (he _ hp)
  obtain ⟨J,hJ,hJ'⟩ := push_any hg hs' hf h.1 h.2 hu hl
    (hs hp.1) (fun h => inner_ne h hp.1) hx
  intro hn
  have hq := hn hG hJ
  rw [←hq] at hJ'
  obtain ⟨_,_,_,_,rfl⟩ := hG
  exact hJ' (mem_range_self 0) (hG' (mem_range_self 0))

theorem no_disk (h : ∀ᶠ d in 𝓝[>] (0:ℝ), L.outside f g K d)
    (hf : Hopf.Clean f 0) (ha : Hopf.first f 0<0) (hr : Rotor f) : ¬Guard g K := by
  intro hK
  have hl := nearby (leading_of_good_infinity hf.infinite) hf.simple hf.positive
  have he := hf.near (Hopf.cubic hf.zero hf.trace hf.positive ha.ne)
  have hm : ∀ᶠ d in 𝓝[>] (0:ℝ), {G | (field (bias f d)).PeriodicOrbit G}.Subsingleton := by
    have ht := ((bias_limit f 1).prodMk_nhds (tendsto_const_nhds (x:=(0:Plane)))).eventually he
    simp only [one_mul] at ht
    filter_upwards [ht,self_mem_nhdsWithin] with d hh hd
    have hs : 0<tr (bias f d) 0 := by rw [bias_tr,hf.trace,zero_add];exact mul_pos (by norm_num) hd
    obtain ⟨hu,hv⟩ := (hh (hr.biased d).base).2 (mul_neg_of_pos_of_neg hs ha)
    have hz : (field (bias f d)).cycles.encard≤1 := le_of_eq (congrArg Prod.fst hv)
    exact fun G hG J hJ => encard_le_one_iff_subsingleton.mp hz
      (Return.orbit_isolated (nonneutral hu) hG) (Return.orbit_isolated (nonneutral hu) hJ)
  have hv := weak_birth hf.zero hf.trace hf.positive (t:=2) (by linarith only [ha])
    (L.contR.continuousAt.preimage_mem_nhds ((inner_open hK.finiteSize.isClosed).mem_nhds (L.zero.symm ▸ hK.origin)))
  obtain ⟨d,hd,⟨hn,h⟩,⟨hs,he⟩,⟨_,he'⟩,G,hG,hsub⟩ :=
    (eventually_mem_nhdsWithin.and ((hm.and h).and (((bias_limit f 1).eventually hl).and
      (((bias_limit f 2).eventually hl).and hv)))).exists
  rw [one_mul] at hs he
  exact h.pair hK hd (periodic_guard (hr.biased _) he' hG.1.1.1 hG.1.2.2)
    (RegularRim.of_orbit hG.1.1.1) hsub hr (by rw [bias_tr,hf.trace,zero_add];exact mul_pos (by norm_num) hd) he hs hn

end Deform
end Chambers.Wheel