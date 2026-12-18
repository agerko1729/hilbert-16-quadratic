import Trap261

/-! A minimum, a maximum and a higher minimum define a trapping
region. All walls belong to the same saddle connection. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Ridge
open FourCycles (Frame)

variable {B : Frame} {f : Coeff} {N : Network f} {A C : Space} {z : ℝ → Space}

theorem no_rising (hb : ang f B.v = 0) (hz : N.Track A C z) (hw : ∀ t, 0 < (z t).2)
    (P : Peak (R B f ∘ z)) (hg : H B (z P.a) < H B (z P.c)) : False := by
  let y := H B ∘ z
  let u := R B f ∘ z
  have hy : Continuous y := continuous_iff_continuousAt.mpr fun t =>
    (H_cont (hw t)).comp hz.orbit.cont.continuousAt
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun t =>
    (R_cont (hw t)).comp hz.orbit.cont.continuousAt
  have hmono : StrictMonoOn y (Icc P.a P.b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hy.continuousOn
    rw [interior_Icc]
    intro t ht
    rw [show deriv y t = _ from (H_rate hz.orbit B (hw t)).deriv]
    exact mul_pos (hw t) (P.pos t ht)
  have hanti : StrictAntiOn y (Icc P.b P.c) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hy.continuousOn
    rw [interior_Icc]
    intro t ht
    rw [show deriv y t = _ from (H_rate hz.orbit B (hw t)).deriv]
    exact mul_neg_of_pos_of_neg (hw t) (P.neg t ht)
  let lo := y P.c
  let hi := y P.b
  have hlt : lo < hi := hanti ⟨le_rfl,P.bc.le⟩ ⟨P.bc.le,le_rfl⟩ P.bc
  obtain ⟨s,hs,hlo⟩ := intermediate_value_Ioo P.ab.le hy.continuousOn (show lo ∈ Ioo (y P.a) (y P.b) from ⟨hg,hlt⟩)
  have hm := hmono.mono (Icc_subset_Icc_left hs.1.le)
  have he₁ : y '' Icc s P.b = Icc lo hi := by
    rw [← hlo]
    exact hy.continuousOn.image_Icc_of_monotoneOn hs.2.le hm.monotoneOn
  have he₂ : y '' Icc P.b P.c = Icc lo hi :=
    hy.continuousOn.image_Icc_of_antitoneOn P.bc.le hanti.antitoneOn
  obtain ⟨v,hv,hv'⟩ := graph hlt.le hy hu hm.injOn he₁
  obtain ⟨w,hwc,hw'⟩ := graph hlt.le hy hu hanti.injOn he₂
  have hu₀ : u P.b = 0 := P.mid
  have hu₁ : u P.c = 0 := P.right
  have hu' : v hi = 0 := (hv' P.b ⟨hs.2.le,le_rfl⟩).trans hu₀
  have hl' : w hi = 0 := (hw' P.b ⟨le_rfl,P.bc.le⟩).trans hu₀
  have hlow : w lo = 0 := (hw' P.c ⟨P.bc.le,le_rfl⟩).trans hu₁
  have hvpos (k) (hk : k ∈ Ico lo hi) : 0 < v k := by
    obtain ⟨t,ht,rfl⟩ := he₁.symm ▸ (show k ∈ Icc lo hi from ⟨hk.1,hk.2.le⟩)
    rw [hv' t ht]
    exact P.pos t ⟨hs.1.trans_le ht.1,ht.2.lt_of_ne (by rintro rfl; exact lt_irrefl _ hk.2)⟩
  have hvnonneg (k) (hk : k ∈ Icc lo hi) : 0 ≤ v k := by
    rcases hk.2.eq_or_lt with e|e
    · rw [e,hu']
    · exact (hvpos k ⟨hk.1,e⟩).le
  have hwnonpos (k) (hk : k ∈ Icc lo hi) : w k ≤ 0 := by
    obtain ⟨t,ht,rfl⟩ := he₂.symm ▸ hk
    rw [hw' t ht]
    rcases ht.1.eq_or_lt with e|e
    · rw [← e,hu₀]
    rcases ht.2.eq_or_lt with e'|e'
    · rw [e',hu₁]
    exact (P.neg _ ⟨e,e'⟩).le
  have slope' (k : ℝ) (hk : k ∈ Icc lo hi) : slope B f k ≠ 0 := by
    rcases hk.2.eq_or_lt with eq|h
    · rw [eq]
      exact regular_turn hb hz.orbit hw ⟨_,_,hg.ne⟩ P.mid
    intro e
    have one (t) (h : y t = k) : u t = drive B f 0 k := by
      change H B (z t) = k at h
      change R B f (z t) = _
      rw [formula hb,h,e,zero_mul,add_zero]
    obtain ⟨t,ht,ht'⟩ := he₁.symm ▸ hk
    obtain ⟨r,hr,hr'⟩ := he₂.symm ▸ hk
    have h₁ := hv' t ht
    have h₂ := hw' r hr
    rw [ht', one t ht'] at h₁
    rw [hr', one r hr'] at h₂
    linarith [hvpos k ⟨hk.1,h⟩,hwnonpos k hk]
  let G : Lens B f := ⟨hb,lo,hi,hlt,w,v,hwc,hv,slope',hwnonpos,hvnonneg,hlow,hl'.trans hu'.symm⟩
  have arc (t) (ht : t ∈ Icc s P.c) : z t ∈ G.region := by
    refine ⟨hz.orbit.mem _,hw _,?_⟩
    change y t ∈ Icc lo hi ∧ w (y t) ≤ u t ∧ u t ≤ v (y t)
    rcases le_total t P.b with h|h
    · have hh := he₁ ▸ mem_image_of_mem y (show t ∈ Icc s P.b from ⟨ht.1,h⟩)
      rw [← hv' t ⟨ht.1,h⟩]
      exact ⟨hh,(hwnonpos _ hh).trans (hvnonneg _ hh),le_rfl⟩
    · have hh := he₂ ▸ mem_image_of_mem y (show t ∈ Icc P.b P.c from ⟨h,ht.2⟩)
      rw [← hw' t ⟨h,ht.2⟩]
      exact ⟨hh,le_rfl,(hwnonpos _ hh).trans (hvnonneg _ hh)⟩
  have locate (p) (hp : p ∈ G.region) (hw'₀ : G.wall p) : ∃ t ∈ Icc s P.c, z t = p := by
    have ht : H B p ∈ Icc lo hi := hp.2.2.1
    have hit (t : ℝ) (h : y t = H B p) (h' : u t = R B f p) : z t = p := by
      have hv := rewind hb hp.1 hp.2.1 (slope' _ ht)
      change H B (z t) = H B p at h
      change R B f (z t) = R B f p at h'
      rw [← h,← h',rewind hb (hz.orbit.mem t) (hw t) (h.symm ▸ slope' _ ht)] at hv
      exact hv
    rcases hw'₀ with e|e
    · obtain ⟨t,ht,he⟩ := he₂.symm ▸ ht
      exact ⟨t,⟨hs.2.le.trans ht.1,ht.2⟩,hit t he ((hw' t ht).symm.trans ((congrArg w he).trans e))⟩
    · obtain ⟨t,ht,he⟩ := he₁.symm ▸ ht
      exact ⟨t,⟨ht.1,ht.2.trans P.bc.le⟩,hit t he ((hv' t ht).symm.trans ((congrArg v he).trans e.symm))⟩
  have h : Trap G z s P.c := ⟨hz.orbit,(hs.2.trans P.bc).le,arc,locate,
    G.lift_off hz.orbit (hw P.c) rfl (hu₁.trans_lt (hvpos _ ⟨le_rfl,hlt⟩)) P.depart⟩
  exact hg.not_ge (h.circuit hz P.a).2.2.1.1

end Chambers.Ridge
