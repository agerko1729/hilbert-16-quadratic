import SkiesRoof261

/-! The limiting parameters of the finite secant motion. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Trim
open Chambers.Trine
variable (w : Data)
def merge (i : ℝ) := both w i (i*(1-i))
def data (i : ℝ) := (merge w i).progress
def ratio (i : ℝ) := (1-i)*(1+i*(merge w i).e)/(1+i*(1-i)*(merge w i).e)
structure Tip (z : Data) : Prop where
  k : 1<z.k
  A : 0<z.A
  v : 0<z.v
  B : z.B=0
  C : z.C=0
  X : 0<z.excess

variable {w} {i : ℝ}
theorem zero_ok (h : w.Roots) : (merge w 0).Ok := by
  refine ⟨h,⟨le_rfl,h.posB.le⟩,?_⟩
  simpa [merge,both] using h.hC.le
theorem mid_ok (h : w.Roots) (hi : i∈Ioo 0 (min 1 w.C)) : (merge w i).Full ∧ i<w.B := by
  have hu := hi.2.trans_le (min_le_left _ _)
  have hv := hi.2.trans_le (min_le_right _ _)
  have hp := mul_pos hi.1 (sub_pos.mpr hu)
  have hh : i*(1-i)< i := by linarith only [sq_pos_of_pos hi.1]
  exact ⟨⟨⟨h,⟨hi.1.le,(hv.trans h.hB).le⟩,⟨hp.le,(hh.trans hv).le⟩⟩,hp,hh⟩,hv.trans h.hB⟩
theorem ratio_val (h : (merge w i).Ok) : (data w i).C=(data w i).B*ratio w i := by
  let r := merge w i
  change r.x r.c=r.x r.b*((1-i)*(1+r.b*r.e)/(1+r.c*r.e))
  have hr : r.Ok := h
  rw [hr.xb,hr.xc]
  field_simp [(hr.plus hr.c.1).ne']
  rw [show r.c=r.b*(1-i) from rfl];ring
theorem merge_cont (h : w.Roots) : Motion (merge w) 0 :=
  smooth (w:=w) (i:=0) (B:=id) (C:=fun i=>i*(1-i)) (zero_ok h) continuousAt_id (by fun_prop)
theorem ratio_cont (h : w.Roots) : ContinuousAt (ratio w) 0 := by
  have he := (merge_cont h).e
  unfold ratio;fun_prop (disch := simp)
theorem ratio_zero : ratio w 0=1 := by simp [ratio]

theorem tip (h : w.Roots) (hw : w.Left) : Tip (data w 0) := by
  let r := merge w 0
  have hr : r.Ok := zero_ok h
  have hb : r.b=0 := rfl
  have hc : r.c=0 := zero_mul _
  have hu := hr.us
  have ht := hr.ts
  simp only [hb,hc,mul_zero,zero_add,sub_zero] at hu ht
  have hg : r.w.B*r.w.C<r.bound := by
    apply (lt_div_iff₀ (add_pos_of_pos_of_nonneg hr.dp (mul_nonneg hr.root.posA.le hr.tc))).mpr
    have hv := mul_pos (mul_pos (add_pos hr.root.posK hr.dp) (sub_pos.mpr hr.root.hA))
      (sub_pos.mpr (hr.root.hB.trans hr.root.hA))
    unfold j gap d Data.Wlimit at *
    linarith only [hu,congrArg (r.w.A*·) ht,hv]
  have hl : r.w.B*r.w.C<r.drop := lt_min (lt_add_of_pos_left _ (h.left_needs hw).1) hg
  have hp : 0<r.progress.phase := by
    rw [progress,hr.phase];exact mul_pos (mul_pos hr.ap hr.dp) (sub_pos.mpr hl)
  have hv : r.progress.B=0 := by change r.x r.b=0;simp [x,hb]
  have he : r.progress.C=0 := by change r.x r.c=0;simp [x,hc]
  refine ⟨hr.kp,hr.Ap,hr.vp,hv,he,?_⟩
  change 0<r.progress.excess
  rwa [Data.excess,hv,zero_mul,add_zero]

theorem map_tip (h : w.Roots) (hw : w.Left) (q : Plane) (hq : w.splitLine q<0) :
    ((merge w 0).map q).1<0 := by
  have hm := zero_ok h
  have ht := tip h hw
  have he := hm.split q (merge w 0).drop
  change (data w 0).splitLine _=(merge w 0).d*w.splitLine q at he
  simp only [Data.splitLine,ht.B,ht.C,zero_mul,add_zero,sub_zero] at he
  exact he.trans_lt (mul_neg_of_pos_of_neg hm.dp hq)

theorem Tip.pos_fee {t : ℝ} (h : Tip w) (ht : 0<t) : 0<w.fee t := by
  refine lt_min (div_pos h.X (pow_pos ht 3)) ?_
  have hp := div_pos h.A (sq_pos_of_pos ht)
  have hk := zero_lt_one.trans h.k
  unfold Data.cap;rw [h.B,h.C,sub_zero]
  exact add_pos (sq_pos_of_pos hp) (mul_pos (mul_pos hk hp) hp)

theorem Tip.choose (h : Tip w) : ∃T,1<T ∧ (w.bent T).Large := by
  let T := 2+Data.floorV w.k w.A/w.v
  have ht : 1<T := lt_add_of_lt_of_nonneg (by norm_num) (div_pos (h.A.trans (Data.floor_high h.k h.A)) h.v).le
  refine ⟨T,ht,?_⟩
  unfold Data.Large;rw [w.bent_A]
  change Data.floorV w.k (w.A/T^2)<w.v
  rw [show Data.floorV w.k (w.A/T^2)=Data.floorV w.k w.A/T^2 by unfold Data.floorV;ring]
  apply (div_lt_iff₀ (sq_pos_of_pos (zero_lt_one.trans ht))).mpr
  have hu : Data.floorV w.k w.A/w.v<T^2 := by
    have hv : T<T^2 := by nlinarith only [ht]
    exact (lt_add_of_pos_left _ (by norm_num : (0:ℝ)<2)).trans hv
  linarith only [(div_lt_iff₀ h.v).mp hu]
end Chambers.Skies.Trim