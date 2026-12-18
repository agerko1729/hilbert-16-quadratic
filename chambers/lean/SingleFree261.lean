import SingleMove261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Branch.Mixed.Gear
variable {z : Gear}
def distance (z : Gear) := Real.sqrt (z.a-z.B)
def span (z : Gear) := Real.sqrt z.u
def Free (z : Gear) := z.r<2*(z.span-z.distance) ∧ z.r+z.distance≠0
def time (z : Gear) := z.d/2+z.distance
theorem Live.dist (h : z.Live) : 0<z.distance := Real.sqrt_pos.mpr (sub_pos.mpr h.width)
theorem Live.dist2 (h : z.Live) : z.distance^2=z.a-z.B := Real.sq_sqrt (sub_nonneg.mpr h.width.le)
theorem Live.span2 (h : z.Live) : z.span^2=z.u := Real.sq_sqrt (h.a.trans h.scale).le
theorem Live.larger (h : z.Live) : z.distance<z.span :=
  Real.sqrt_lt_sqrt (sub_nonneg.mpr h.width.le) (by linarith only [h.scale,h.amp])
theorem Live.future (h : z.Live) (hn : ¬z.Node) : 0<z.time := by
  unfold Gear.time
  have he : z.d^2<4*(z.a-z.B) := lt_of_not_ge hn
  by_contra! ht
  have hh := (sq_le_sq₀ (mul_pos (by norm_num : (0:ℝ)<2) h.dist).le
    (neg_pos.mpr h.other).le).mpr (show 2*z.distance ≤ -z.d by linarith only [ht])
  nlinarith only [he,hh,h.dist2]
theorem Live.finish (h : z.Live) : (z.drift z.time).Node := by
  unfold Gear.Node;rw [turn_drift]
  unfold Gear.drift Gear.time
  dsimp;linarith only [h.dist2]
theorem Live.passes (h : z.Live) (hf : z.Free) {s : ℝ} (hs : s∈Icc 0 z.time) :
    (z.drift s).Live := by
  have ha : z.m<z.span := by
    by_contra! hn
    exact (h.span2 ▸ pow_le_pow_left₀ (h.dist.trans h.larger).le hn 2).not_gt h.roots
  have he : -z.span<z.m-s := by
    have hh := hs.2
    unfold Gear.time d at hh
    linarith only [hh,hf.1]
  have hm : z.m-s<z.span := by linarith only [ha,hs.1]
  have hp := mul_pos (sub_pos.mpr hm) (sub_pos.mpr he)
  apply h.drift hs.1 (by linarith only [h.span2,hp])
  rcases le_total z.r 0 with hr|hr
  · have hw := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hr
    unfold Gear.time d at hw
    linarith only [h.dist2,sq_pos_of_ne_zero hf.2,hw]
  linarith only [h.split,mul_nonneg hs.1 hr]
end Chambers.Twin.Branch.Mixed.Gear