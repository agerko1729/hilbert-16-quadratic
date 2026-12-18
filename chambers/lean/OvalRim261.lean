import OvalStrip261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Fact.Shape
variable {u : Shape} {b : ℝ} {i : Bool}

def limitD (i : Bool) (q D : ℝ) := if i then (1+2*q)*(1-D) else 1+2*q
def roof (i : Bool) (q D : ℝ) := 1-D-limitD i q D/q
def door (q D s : ℝ) := max 0 (1+2*q-q*(1-D-s))
def floor (q D s : ℝ) := max (s^2/4) ((door q D s)^2 / (4*(1-q)*q*D))

structure Rim (i : Bool) (u : Shape) : Prop where
  lo : 0<u.q
  hi : u.q<1
  right : 0<u.D
  roof : u.s<roof i u.q u.D
  floor : floor u.q u.D u.s<u.P

theorem roof_iff (h : 0<u.q) : u.s<roof i u.q u.D ↔ limitD i u.q u.D < u.d := by
  unfold roof d
  rw [lt_sub_comm,div_lt_iff₀ h,mul_comm]
theorem floor_iff (h : 0<u.q) (hk : u.q<1) (hr : 0<u.D) :
    floor u.q u.D u.s < u.P ↔ u.s^2<4*u.P ∧ u.edge^2<u.width := by
  have hv : 0<4*(1-u.q)*u.q*u.D := by positivity
  unfold floor
  rw [max_lt_iff,div_lt_iff₀ (by norm_num : (0:ℝ)<4),div_lt_iff₀ hv]
  simp only [mul_comm u.P]
  rfl
theorem hi_iff (h : 0<u.D) : limitD true u.q u.D<u.d ↔ u.start<u.stop := by
  have he : u.stop-u.start=(1+u.D)*(u.d-limitD true u.q u.D) := by
    simp [stop,start,limitD];ring
  rw [←sub_pos (a:=u.stop),he,mul_pos_iff_of_pos_left (show 0<1+u.D by linarith),sub_pos]
theorem lo_iff : limitD false u.q u.D < u.d ↔ u.start<0 := by simp [start,limitD]
theorem Rim.base (h : Rim i u) : u.Base :=
  ⟨h.lo,h.hi,h.right,((floor_iff h.lo h.hi h.right).mp h.floor).1⟩
theorem Rim.fit (h : Rim i u) : u.edge^2<u.width :=
  ((floor_iff h.lo h.hi h.right).mp h.floor).2
theorem Rim.below (h : Rim false u) : u.start<0 := lo_iff.mp ((roof_iff h.lo).mp h.roof)
theorem Rim.go (h : Rim i u) : limitD true u.q u.D<u.d := by
  have hr := (roof_iff h.lo).mp h.roof
  cases i
  · simp [limitD] at hr ⊢
    linarith only [hr,h.right,mul_pos h.lo h.right]
  exact hr
theorem Rim.last (h : Rim i u) : u.edge < u.stop := by
  have hs := h.go
  have hl := (hi_iff h.right).mp hs
  apply max_lt_iff.mpr
  change (1+2*u.q)*(1-u.D)<u.d at hs
  exact ⟨mul_pos h.right (by linarith only [h.lo,hs]),hl⟩
theorem Rim.alone (h : Rim i u) : u.Alone u.edge := by
  have he := h.base.ends h.fit
  have hn : 0<tr (u.F u.edge) u.N := by
    rw [F,tn u _ h.right.ne'];exact div_pos (sub_pos.mpr h.last) h.right
  rcases le_or_gt u.start 0 with hl|hl
  · have hd : u.edge=0 := max_eq_left hl
    apply he.negative (show u.edge≤0 by rw [hd])
    rw [tm,hd];exact sub_nonneg.mpr hl
  have hd : u.edge=u.start := max_eq_right hl.le
  apply he.absent_bottom (show 0<u.edge from hd.symm ▸ hl) _ hn
  rw [tm,hd,sub_self]

theorem Strip.rim (h : u.Strip b) (hs : i=false → b≤0) : Rim i u := by
  have hr : limitD i u.q u.D<u.d := by
    cases i
    · exact lo_iff.mpr (h.first.trans_le (hs rfl))
    exact (hi_iff h.right).mpr (h.first.trans h.last)
  have hw : |u.edge|≤|b| := by
    rw [abs_of_nonneg (show 0≤u.edge from le_max_left _ _)]
    exact max_le (abs_nonneg _) (h.first.le.trans (le_abs_self _))
  exact ⟨h.lo,h.hi,h.right,(roof_iff h.lo).mpr hr,
    (floor_iff h.lo h.hi h.right).mpr ⟨h.gap,(sq_le_sq.mpr hw).trans_lt h.fits⟩⟩
end Chambers.Fence.Fact.Shape
