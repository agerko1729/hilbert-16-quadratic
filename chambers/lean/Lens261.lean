import Height261
import Turns261

/-! The closed lens between two consecutive monotone arcs of a
trajectory. On the entire height interval the velocity coordinates
are nonsingular. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Ridge
open FourCycles (Frame)

structure Lens (B : Frame) (f : Coeff) where
  root : ang f B.v = 0
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  L : ℝ → ℝ
  U : ℝ → ℝ
  lc : Continuous L
  uc : Continuous U
  slope' : ∀ s ∈ Icc lo hi, slope B f s ≠ 0
  lsign : ∀ s ∈ Icc lo hi, L s ≤ 0
  usign : ∀ s ∈ Icc lo hi, 0 ≤ U s
  bottom : L lo = 0
  top : L hi = U hi

namespace Lens
variable {B : Frame} {f : Coeff} (G : Lens B f) {z : ℝ → Space} {p : Space}

def band : Set (ℝ × ℝ) := {q | q.1 ∈ Icc G.lo G.hi ∧ G.L q.1 ≤ q.2 ∧ q.2 ≤ G.U q.1}
def region : Set Space := {p | p ∈ disk ∧ 0 < p.2 ∧ (H B p,R B f p) ∈ G.band}

theorem band_compact : IsCompact G.band := by
  have h : IsClosed G.band := (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le (G.lc.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (G.uc.comp continuous_fst)))
  have hs : IsCompact (Icc G.lo G.hi) := isCompact_Icc
  obtain ⟨m,hm⟩ := (hs.image G.lc).bddBelow
  obtain ⟨M,hM⟩ := (hs.image G.uc).bddAbove
  apply (hs.prod (isCompact_Icc (a:=m) (b:=M))).of_isClosed_subset h
  rintro q ⟨hq,hl,hu⟩
  exact ⟨hq,(hm (mem_image_of_mem _ hq)).trans hl,hu.trans (hM (mem_image_of_mem _ hq))⟩

theorem closed : IsClosed G.region := by
  have hc : ContinuousOn (backward B f) G.band :=
    fun q hq => (backward_cont (G.slope' _ hq.1)).continuousWithinAt
  suffices h : G.region = backward B f '' G.band by
    rw [h]; exact (G.band_compact.image_of_continuousOn hc).isClosed
  apply Subset.antisymm
  · rintro p ⟨hd,hw,hp⟩
    exact ⟨_,hp,rewind G.root hd hw (G.slope' _ hp.1)⟩
  rintro _ ⟨q,hq,rfl⟩
  refine ⟨Lift.up_disk _,by rw [backward,Lift.height]; exact inv_pos.mpr (Lift.speed_pos _),?_⟩
  have h : H B (backward B f q) = q.1 := by simp [H,backward]
  have he : R B f (backward B f q) = q.2 := by
    rw [formula G.root,h]
    simp only [X,backward,Lift.affine_up,Frame.x_point,mul_div_cancel₀ _ (G.slope' _ hq.1)]
    ring
  rwa [he,h]

theorem near_upper (hw : 0 < p.2) (ht : H B p < G.hi) (hu : R B f p < G.U (H B p)) :
    ∀ᶠ q in 𝓝 p, 0 < q.2 ∧ H B q < G.hi ∧ R B f q < G.U (H B q) :=
  (continuousAt_const.eventually_lt continuousAt_snd hw).and
    (((H_cont hw).eventually_lt continuousAt_const ht).and
      ((R_cont hw).eventually_lt (G.uc.continuousAt.comp (H_cont hw)) hu))

theorem near (hw : 0 < p.2) (ht : H B p ∈ Ioo G.lo G.hi)
    (hl : G.L (H B p) < R B f p) (hu : R B f p < G.U (H B p)) :
    ∀ᶠ q in 𝓝 p, q ∈ disk → q ∈ G.region := by
  filter_upwards [G.near_upper hw ht.2 hu,continuousAt_const.eventually_lt (H_cont hw) ht.1,
    (G.lc.continuousAt.comp (H_cont hw)).eventually_lt (R_cont hw) hl]
    with q h₁ h₂ h₃ hd
  exact ⟨hd,h₁.1,⟨h₂.le,h₁.2.1.le⟩,h₃.le,h₁.2.2.le⟩

theorem lift_off {a : ℝ} (hz : Trajectory f z) (hw : 0 < (z a).2)
    (he : H B (z a) = G.lo) (hu : R B f (z a) < G.U (H B (z a)))
    (hr : ∀ᶠ t in 𝓝[>] a, 0 < R B f (z t)) :
    ∀ᶠ t in 𝓝[>] a, z t ∈ G.region := by
  obtain ⟨b,hab,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  have hw' := hz.height_pos hw
  have hm : StrictMonoOn (H B ∘ z) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun t _ => (H_rate hz B (hw' t)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(H_rate hz B (hw' t)).deriv]
    exact mul_pos (hw' t) (h ht)
  have h₁ := (hz.cont.tendsto a).eventually (G.near_upper hw (he.symm ▸ G.lt) hu)
  filter_upwards [Ioo_mem_nhdsGT hab,h₁.filter_mono nhdsWithin_le_nhds] with t ht ht'
  have hlt := hm ⟨le_rfl,hab.le⟩ ⟨ht.1.le,ht.2.le⟩ ht.1
  have hi : H B (z t) ∈ Icc G.lo G.hi := ⟨he ▸ hlt.le,ht'.2.1.le⟩
  exact ⟨hz.mem _,ht'.1,hi,(G.lsign _ hi).trans (h ht).le,ht'.2.2.le⟩

def wall (p : Space) : Prop := G.L (H B p) = R B f p ∨ R B f p = G.U (H B p)

theorem strict (hp : p ∈ G.region) (hn : ¬G.wall p) :
    H B p < G.hi ∧ G.L (H B p) < R B f p ∧ R B f p < G.U (H B p) := by
  have hl := hp.2.2.2.1.lt_of_ne (fun e => hn (.inl e))
  have hu := hp.2.2.2.2.lt_of_ne (fun e => hn (.inr e))
  refine ⟨hp.2.2.1.2.lt_of_ne (fun h => ?_),hl,hu⟩
  have hh : G.L (H B p) < G.U (H B p) := hl.trans hu
  change H B p = G.hi at h
  rw [h,G.top] at hh
  exact lt_irrefl _ hh

theorem knot_near (hp : p ∈ G.region) (hn : ¬G.wall p) (he : compact f p = 0) :
    ∀ᶠ q in 𝓝 p, q ∈ disk → q ∈ G.region := by
  obtain ⟨ht,hl,hu⟩ := G.strict hp hn
  have he' : R B f p = 0 := by simp [R,(finite_zero hp.2.1.ne' he).2,Frame.y,FourCycles.wedge]
  have hr : G.lo < H B p := hp.2.2.1.1.lt_of_ne (by
    intro hh
    change G.lo = H B p at hh
    rw [he',← hh,G.bottom] at hl
    exact lt_irrefl _ hl)
  exact G.near hp.2.1 ⟨hr,ht⟩ hl hu

theorem off_wall {a} (hz : Trajectory f z) (hp : z a ∈ G.region) (hn : ¬G.wall (z a)) :
    ∀ᶠ t in 𝓝[>] a, z t ∈ G.region := by
  obtain ⟨ht,hl,hu⟩ := G.strict hp hn
  rcases hp.2.2.1.1.eq_or_lt with h|h
  · change G.lo = H B (z a) at h
    rw [← h,G.bottom] at hl
    apply G.lift_off hz hp.2.1 h.symm hu
    exact (((R_cont hp.2.1).comp hz.cont.continuousAt).tendsto.eventually
      (eventually_gt_nhds hl)).filter_mono nhdsWithin_le_nhds
  · have hh := (hz.cont.tendsto a).eventually (G.near hp.2.1 ⟨h,ht⟩ hl hu)
    exact (hh.mono fun t h => h (hz.mem t)).filter_mono nhdsWithin_le_nhds

end Lens
end Chambers.Ridge
