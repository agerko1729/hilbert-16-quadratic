import SctCutPeg261

/-! A local comparison through a proper continuous
    change of coordinates. Smoothness is needed only
    at preimages of the later rim. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift
open Node.Elliptic (Sole)

structure Deform where
  R : Plane → Plane
  zero : R 0=0
  contR : Continuous R
  proper : ∀ S,IsCompact S → IsCompact (R ⁻¹' S)
namespace Deform
variable (L : Deform)
def disk (K : Set Plane) := L.R ⁻¹' closure (inner K)
def exits (f g : Coeff) (K : Set Plane) := ∀ p,L.R p ∈ rim K →
  DifferentiableAt ℝ L.R p ∧
    (0<wedge (fderiv ℝ L.R p (vel f p)) (vel g (L.R p)) ∨
      0<(fderiv ℝ L.R p (vel f p)).1 ∧ ∀ q∈closure (inner K),q.1≤(L.R p).1)
def pushes (f : Coeff) (K : Set Plane) := ∀ p∈L.disk K,p≠0 → ∀ s : ℝ,vel f p=s • p → 0<s
def outside (f g : Coeff) (K : Set Plane) (d : ℝ) := L.exits (bias f d) g K ∧ L.pushes (bias f d) K

variable {L} {p : Plane} {z : ℝ → Space} {f g k : Coeff} {K H : Set Plane} {t d : ℝ}

theorem exits.run (he : L.exits f g K) (h : Guard g K) (hz : Trajectory f z)
    (hw : 0<(z 0).2) (ha : L.R (affine (z 0))∈inner K) (ht : t≤0) :
    L.R (affine (z t))∈inner K := by
  apply no_entry (inner_open h.finiteSize.isClosed) (L.contR.comp (affine_cont hz hw)) _ ha ht
  intro u hc hn
  have hp := (h.closure_cases hc).resolve_left hn
  have hw := hz.height_pos hw u
  obtain ⟨hd,he⟩:=he _ hp
  have hd:=hd.hasFDerivAt.comp_hasDerivAt u (hz.affine_rate hw.ne')
  rcases he with he|⟨he,hq⟩
  · apply h.curve_exit hd hp
    rw [map_smul,wedge_scale₁]
    exact mul_pos hw he
  have ht : 0<(fderiv ℝ L.R (affine (z u)) ((z u).2 • vel f (affine (z u)))).1 := by
    rw [map_smul,Prod.smul_fst,smul_eq_mul];exact mul_pos hw he
  have hd' : HasDerivAt (fun t=>(L.R (affine (z t))).1) ((fderiv ℝ L.R (affine (z u)) ((z u).2 • vel f (affine (z u)))).1) u:=hd.fst
  have hf:=hd'.sub_const ((L.R (affine (z u))).1)
  filter_upwards [Ridge.rising (by simp) (hf.deriv.trans_gt ht)] with t ht hh
  exact (sub_pos.mp ht).not_ge (hq _ hh)

theorem pushes.sole (hp : L.pushes f K) (hh : p∈L.disk K) (hv : vel f p=0) : p=0 := by
  by_contra hn;exact lt_irrefl _ (hp _ hh hn 0 (by simp [hv]))
theorem pushes.speed (hp : L.pushes f K) (hr : Rotor f) (hz : Trajectory f z)
    (hw : 0 < (z 0).2) (ha : 0 < spin f (affine (z 0)))
    (hm : ∀ t ≤ 0, affine (z t) ∈ L.disk K) (ht : t ≤ 0) :
    0 < spin f (affine (z t)) := by
  rcases ht.eq_or_lt with rfl|ht
  · exact ha
  by_contra! hn
  have hh : 0 < -spin f (affine (z 0)) := by
    apply FourCycles.Excursion.upcross (f:=fun t => -spin f (affine (z t))) ht
      (fun u _ => (spin_diff hz hw u).neg) _ (neg_nonneg.mpr hn)
    intro u hu he
    have he := neg_eq_zero.mp he
    have hw := hz.height_pos hw u
    have hn : affine (z u) ≠ 0 := fun he => hz.affine_moving hw.ne' (he.symm ▸ hr.base)
    obtain ⟨r,hv⟩ := Equator.proportional hn he
    change 0 < deriv (-(fun t => spin f (affine (z t)))) u
    rw [(spin_d hr hz hw he hv).neg.deriv,neg_neg]
    exact mul_pos (mul_pos hw (hp _ (hm _ hu.2) hn r hv)) (hr.rot _ hn)
  exact (neg_neg_of_pos ha).not_gt hh

theorem push_orbit (h : Guard g K) (hr : Rotor f) (hs0 : Sole f) (b : Guard k H) (he : L.exits f g K) (hp : L.pushes f K) (hi : Enters f k H)
    (hf : (zeros f).Finite) {q : Plane} (hm : L.R q ∈ inner K) (ho : q ∉ inner H) (ha : 0 < spin f q) :
    ∃ G, (field f).PeriodicOrbit G ∧ G ⊆ (inner H)ᶜ ∧ FourCycles.Surrounds G 0 := by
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
  exact ⟨G,hg,fun _ hx => (hG hx).1.2,hs0.surrounds _ hg⟩


theorem outside.two (h : L.outside f g K d) (hg : Guard g K) (hd : 0<d)
    (hf : Guard (bias f (2*d)) H) (he : RegularRim (bias f (2*d)) H) (hs : H ⊆ L.R ⁻¹' inner K)
    (hr : Rotor f) (ht : 0<tr (bias f d) 0) (hv : Sole (bias f d)) (hl : (zeros (bias f d)).Finite) :
    ¬noPair (bias f d) := by
  have hi : Out (bias f (2*d)) (bias f d) H := by
    intro p _
    refine ⟨d,hd,?_⟩
    rw [bias_vel,bias_vel,add_assoc,←add_smul,two_mul]
  have hs' := hr.biased d
  have hu := hi.enters hf he
  obtain ⟨G,hG,hG',ha⟩ := hf.pull_orbit hs' hu (hi.pull hf he) ht hv.2.1 hl
  obtain ⟨r,_,hp⟩ := hf.point (show ((1,0):Plane)≠0 by simp)
  have hx : 0 < spin (bias f d) (r • (1,0)) := by
    rw [bias_spin,←bias_spin f (2*d)]
    exact (hf.moving hp).resolve_right (he _ hp)
  obtain ⟨J,hJ,hJ',hb⟩ := push_orbit hg hs' hv hf h.1 h.2 hu hl
    (hs hp.1) (fun h => inner_ne h hp.1) hx
  intro hn
  have hq := hn ⟨hG,ha⟩ ⟨hJ,hb⟩
  rw [←hq] at hJ'
  obtain ⟨_,_,_,_,rfl⟩ := hG
  exact hJ' (mem_range_self 0) (hG' (mem_range_self 0))

theorem noGuard (h : ∀ᶠ d in 𝓝[>] (0:ℝ), L.outside f g K d) (hh : Sole f)
    (hf : Hopf.Clean f 0) (ha : Hopf.first f 0<0) (hr : Rotor f) : ¬Guard g K := by
  intro hK
  have hl := nearby (leading_of_good_infinity hf.infinite) hf.simple hf.positive
  have he := hf.near (Hopf.cubic hf.zero hf.trace hf.positive ha.ne)
  have hm : ∀ᶠ d in 𝓝[>] (0:ℝ), noPair (bias f d) := by
    have ht := ((bias_limit f 1).prodMk_nhds (tendsto_const_nhds (x:=(0:Plane)))).eventually he
    simp only [one_mul] at ht
    filter_upwards [ht,self_mem_nhdsWithin] with d hh hd
    have hs : 0<tr (bias f d) 0 := by rw [bias_tr,hf.trace,zero_add];exact mul_pos (by norm_num) hd
    obtain ⟨hu,hv⟩ := (hh (hr.biased d).base).2 (mul_neg_of_pos_of_neg hs ha)
    exact (noPair_near hu (hr.biased d).base (le_of_eq (congrArg Prod.snd hv))).self_of_nhds (hr.biased d).base
  have hv := weak_birth hf.zero hf.trace hf.positive (t:=2) (by linarith only [ha])
    (L.contR.continuousAt.preimage_mem_nhds ((inner_open hK.finiteSize.isClosed).mem_nhds (L.zero.symm ▸ hK.origin)))
  obtain ⟨d,hd,⟨hn,h⟩,⟨⟨hs,_⟩,he⟩,⟨_,he'⟩,G,hG,hsub⟩ :=
    (eventually_mem_nhdsWithin.and ((hm.and h).and (((bias_limit f 1).eventually (hl.and (hh.near (leading_of_good_infinity hf.infinite)))).and
      (((bias_limit f 2).eventually hl).and hv)))).exists
  rw [one_mul] at hs he
  exact h.two hK hd (periodic_guard (hr.biased _) he' hG.1.1.1 hG.1.2.2)
    (RegularRim.of_orbit hG.1.1.1) hsub hr (by rw [bias_tr,hf.trace,zero_add];exact mul_pos (by norm_num) hd) (he (hr.biased _).base) hs hn

end Deform
end Chambers.Wheel