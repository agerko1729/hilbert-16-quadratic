import SkiesMiddleSpeeds261
import SkiesMiddleStretch261

/-! Continuous extension of the square-root coordinate
change from the regular well to the full plane. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Stretch
open Chambers.Affine Wheel Trine
variable {w z : Data} {X U : ℝ} {q : Plane}
def well (w : Data) : Set Plane := {q|1/w.B<q.2+1/w.C}
theorem open_well : IsOpen (well w) := isOpen_lt continuous_const (continuous_snd.add continuous_const)
theorem Z_val (hq : q∈well w) : Z w q=1/(q.2+1/w.C) := by rw [Z,max_eq_left hq.le]
theorem Z_pos (h : w.Roots) (q : Plane) : 0<Z w q :=
  one_div_pos.mpr ((one_div_pos.mpr h.posB).trans_le (le_max_right _ _))
theorem Z_le (h : w.Roots) (q : Plane) : Z w q≤w.B := by
  unfold Z
  simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr h.posB) (le_max_right (q.2+1/w.C) (1/w.B))
theorem Z_cont (h : w.Roots) : Continuous (Z w) := by
  exact continuous_const.div ((continuous_snd.add continuous_const).max continuous_const)
    (fun q=>((one_div_pos.mpr h.posB).trans_le (le_max_right _ _)).ne')
theorem rep (hq : q∈well w) : point w (Z w q) (speed w q)=q := by
  apply Prod.ext
  · unfold point speed;dsimp;ring
  simp [point,Z_val hq]
theorem at_zero (h : w.Roots) : (0:Plane)∈well w := by
  change 1/w.B<0+1/w.C
  rw [zero_add];exact one_div_lt_one_div_of_lt h.hC h.hB
theorem back_zero (h : w.Roots) : back w z 0=0 := by
  simp [back,speed,Z_val (at_zero h)]
theorem forward_zero (h : w.Roots) : forward w z 0=0 := by
  simp [forward,speed,Z_val (at_zero h)]

namespace Wide
variable (h : Wide w z)
include h
theorem link : Z z=Z w := by funext q;unfold Z;rw [h.C,h.B]
theorem path_id : point z X U=point w X U := by unfold point;rw [h.C]
theorem fact_cont : Continuous (fun q=>factor w z (Z w q)) :=
  ((continuous_const.sub (Z_cont h.early)).div (continuous_const.sub (Z_cont h.early))
    (fun q=>(h.base (Z_le h.early q)).ne')).sqrt
theorem speed_cont : Continuous (speed w) := (continuous_fst.sub continuous_const).add (Z_cont h.early)
theorem fcont : Continuous (forward w z) :=
  (((h.fact_cont.mul h.speed_cont).sub (Z_cont h.early)).add continuous_const).prodMk continuous_snd
theorem bcont : Continuous (back w z) :=
  (((h.speed_cont.div h.fact_cont (fun q=>(h.pos (Z_le h.early q)).ne')).sub
    (Z_cont h.early)).add continuous_const).prodMk continuous_snd
theorem undo : LeftInverse (forward w z) (back w z) := by
  intro q
  unfold forward speed
  rw [show Z w (back w z q)=Z w q from rfl]
  unfold back speed;apply Prod.ext
  · dsimp;field_simp [(h.pos (Z_le h.early q)).ne'];ring
  rfl
theorem rep_forward (hq : q∈well w) : forward w z q=point z (Z w q) (factor w z (Z w q)*speed w q) := by
  rw [h.path_id];apply Prod.ext
  · rfl
  exact (congrArg Prod.snd (rep hq)).symm

theorem outward (hx : 0<X) (hB : X≤w.B) (hu : 0≤(w.C-X)*U) :
    factor w z X^2*spin (core w) (point w X U)≤spin (core z) (point z X (factor w z X*U)) := by
  let r := factor w z X
  have hA : (r-1)*(w.C-X)≤r*T w X-T z X :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right h.early.hB.le _) (sub_nonneg.mpr (h.stretch hB))).trans (h.enough hx hB)
  have hv : w.C*X*(spin (core z) (point z X (r*U))-r^2*spin (core w) (point w X U)) =
      r*((w.C-X)*U)*(r*T w X-T z X-(r-1)*(w.C-X)) := by
    unfold spin
    rw [formula h.late h.new hx.ne',formula h.early h.old hx.ne']
    unfold point wedge V
    rw [h.k,h.C,h.force]
    have hr : z.A-X=r^2*(w.A-X) := (h.square hB).symm
    rw [hr];field_simp [h.early.hC.ne'];ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (mul_pos h.early.hC hx)
  exact hv.symm ▸ mul_nonneg (mul_nonneg (h.pos hB).le hu) (sub_nonneg.mpr hA)
theorem pull (hq : q∈well w) (hp : 0<spin (core w) q) {s:ℝ}
    (he : vel (core z) (forward w z q)=s • forward w z q) : s<0 := by
  by_contra! hn
  let X := Z w q
  let U := speed w q
  have hx : 0<X := Z_pos h.early q
  have hb : X≤w.B := Z_le h.early q
  have hv := congrArg Prod.snd he
  rw [h.rep_forward hq,formula h.late h.new hx.ne'] at hv
  change factor w z X*U/X=s*(1/X-1/z.C) at hv
  rw [h.C] at hv
  have hh : (factor w z X*w.C)*U=s*(w.C-X) := by
    field_simp [h.early.hC.ne'] at hv
    linarith only [hv]
  have hU : 0≤(w.C-X)*U := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos (h.pos hb) h.early.hC)
    linarith only [congrArg ((w.C-X)*·) hh,mul_nonneg hn (sq_nonneg (w.C-X))]
  have H := h.outward hx hb hU
  rw [rep hq,←h.rep_forward hq] at H
  have hz : spin (core z) (forward w z q)=0 := by rw [spin,he];unfold wedge;dsimp;ring
  rw [hz] at H
  exact (mul_pos (sq_pos_of_pos (h.pos hb)) hp).not_ge H
end Wide
end Chambers.Skies.Median.Stretch