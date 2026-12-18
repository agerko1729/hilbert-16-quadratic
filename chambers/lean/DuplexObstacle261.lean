import DuplexBayAccess261

/-! Any exception must meet a neutral return when the
horizontal intercept increases. On the positive offset
side it must be an upper return. -/
open Set
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params Orbit ReturnAt Surrounds)
variable {p : Params} {y : ℝ}

structure Neutral (p : Params) where
  m : Plane
  G : Orbit
  R : ℝ → ℝ
  x : ℝ
  high : 0<m.2
  zero : p.field.eval m=0
  holds : Surrounds G m
  back : ReturnAt p.field G R x
  slope : deriv R x=1

theorem Neutral.on_top (h : Bay p) (u : Neutral p) : u.G⊆FourCycles.upperHalfPlane :=
  (Tests.sides h.range u.zero u.high u.back.1 u.holds).1
theorem Neutral.domain (h : Hub p) (u : Neutral p) : ∃ b,
    FourCycles.Positive.Represents p b ∧ 0<b.d ∧ FourCycles.One.SourceDomain p b :=
  necessary h.toBay.range h.q h.k h.gap h.front (u.on_top h.toBay) u.back u.slope.ge

theorem Hub.below (h : Hub p) (hs : 0≤diff p) {m : Plane} (hz : p.field.eval m=0) (hy : m.2<0) :
    Tests.Clean p.field m := by
  have hh : Clear p.flipped := .inr (.inl (by
    rw [flip_diff h.toBay];exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) h.A.le))
  let u := p.flipConjugacy h.A.ne'
  have hpos : 0<(u.map m).2 := div_pos (neg_pos.mpr hy) h.A
  have hx : ContDiff ℝ 3 u.map := by change ContDiff ℝ 3 p.flipPoint;unfold Params.flipPoint;fun_prop
  exact Tests.Clean.pull u hx (h.flip.strict hh (u.equilibrium hz) hpos).clean

theorem Hub.blocked (h : Hub p) (hs : 0≤diff p) (he : model p∉U) : Nonempty (Neutral p) := by
  have hn : neutral (model p) := by
    by_contra hn
    apply he
    exact (regular_iff _).mpr (fun e => e.elim h.no_finite
      (fun e => e.elim h.toBay.oval.infinity (fun e => e.elim hn h.no_circuit)))
  obtain ⟨G,P,x,hP,ha⟩ := (Return.neutral_iff_return _).mp hn
  rw [spec] at hP
  obtain ⟨m,⟨hv,_⟩,hm,_⟩ := FourCycles.periodic_orbit_mark hP.1
  rcases lt_or_gt_of_ne (h.toBay.off hv) with hy|hy
  · exact (h.below hs hv hy _ hm _ _ hP ha).elim
  exact ⟨⟨m,G,P,x,hy,hv,hm,hP,ha⟩⟩

theorem along (hp : p.j≤y) (h : ∀ t∈Icc p.j y,model (rise p t)∈U) :
    JoinedIn U (model p) (model (rise p y)) := by
  have he := ((convex_Icc (𝕜:=ℝ) p.j y).isPathConnected (nonempty_Icc.mpr hp)).image (rising p)
  apply (he.joinedIn _ (mem_image_of_mem _ (left_mem_Icc.mpr hp)) _
    (mem_image_of_mem _ (right_mem_Icc.mpr hp))).mono
  rintro _ ⟨t,ht,rfl⟩;exact h _ ht

theorem Hub.obstacle (h : Hub p) (hs : 0≤diff p) (hg : model p∈U) (hn : ¬Reached p) :
    ∃ y∈Ioo p.j (roof p),Nonempty (Neutral (rise p y)) ∧
      ∀ t∈Ico p.j y,JoinedIn U (model p) (model (rise p t)) := by
  have hf := h.toBay.above (le_rfl : roof p≤roof p)
  have hr : p.j<roof p := lt_of_not_ge (fun he => hn (h.toBay.above he))
  let D := Icc p.j (roof p) ∩ (fun t => model (rise p t)) ⁻¹' Uᶜ
  have ht : IsCompact D := isCompact_Icc.inter_right (open_U.isClosed_compl.preimage (rising _))
  have hd : D.Nonempty := by
    by_contra hh
    apply hn
    apply hf.pre
    exact along hr.le (fun t ht => by by_contra h';exact hh ⟨t,ht,h'⟩)
  obtain ⟨y,⟨hy,hm⟩,hle⟩ := ht.exists_isMinOn hd continuous_id.continuousOn
  have ha := hy.1.lt_of_ne (fun he => hm (by rw [←he];exact hg))
  have hb := hy.2.lt_of_ne (fun he => hm (by rw [he];exact (h.toBay.ready le_rfl).regular))
  refine ⟨y,⟨ha,hb⟩,(h.rises hy.1).blocked (by rwa [delta_fixed]) hm,?_⟩
  intro t hk
  apply along hk.1
  intro k hv
  by_contra hu
  exact (hv.2.trans_lt hk.2).not_ge (hle (show k∈D from ⟨⟨hv.1,(hv.2.trans hk.2.le).trans hb.le⟩,hu⟩))
end Chambers.Fence.Two
