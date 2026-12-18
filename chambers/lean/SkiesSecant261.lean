import SkiesPrune261

/-! Paths through the secant deformation. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Trim
open Chambers.Affine Wheel Trine
variable {w : Data} {r : Trim} {i : ℝ}
def both (w : Data) (b c : ℝ) := Trim.mk w b c
def home (w : Data) := both w w.B w.C
def toStep (r : Trim) (i : ℝ) := both r.w (r.w.B+i*(r.b-r.w.B)) (r.w.C+i*(r.c-r.w.C))

theorem rest (h : w.Roots) (hh : w.Left) : (home w).progress=w := by
  let r := home w
  have hr : r.Ok := ⟨h,⟨h.posB.le,le_rfl⟩,⟨h.hC.le,le_rfl⟩⟩
  have hz : r.weight=1 := div_self (mul_pos hr.midB hr.mc').ne'
  have hu : r.u=0 := by unfold u;rw [hz,one_mul];simp [r,home,both]
  have ht : r.t=0 := by unfold t;rw [hu,hz,one_mul];simp [r,home,both]
  have hv := (h.left_needs hh).2
  rw [w.Wtrace,sub_nonpos] at hv
  change r.progress=w
  simp only [progress,crop,k,A,x,v,X,drop,bound,a,e,d,hu,ht,sub_zero,mul_zero,
    zero_mul,div_one,add_zero,one_mul,mul_one]
  change Data.weave w.k w.A w.B w.C w.v (min w.excess w.Wlimit)=w
  rw [min_eq_left hv,w.weave_id]

theorem step_full (h : r.Full) (hi : i∈Icc 0 1) : (r.toStep i).Full := by
  have hp := Drift.Good.mix h.root.hC h.hc hi
  have he := Drift.Good.mix (sub_pos.mpr h.root.hB) (sub_pos.mpr h.hb) hi
  have hB := mul_nonpos_of_nonneg_of_nonpos hi.1 (sub_nonpos.mpr h.b.2)
  have hC := mul_nonpos_of_nonneg_of_nonpos hi.1 (sub_nonpos.mpr h.c.2)
  refine ⟨⟨h.root,⟨?_,?_⟩,⟨?_,?_⟩⟩,?_,?_⟩ <;> dsimp [toStep,both] <;> linarith only [hp,he,hB,hC]

structure Motion (g : ℝ→Trim) (i : ℝ) : Prop where
  path : Data.Smooth (fun j=>(g j).progress) i
  d : ContinuousAt (fun j=>(g j).d) i
  a : ContinuousAt (fun j=>(g j).a) i
  u : ContinuousAt (fun j=>(g j).u) i
  e : ContinuousAt (fun j=>(g j).e) i
  delta : ContinuousAt (fun j=>(g j).delta) i

theorem smooth {B C : ℝ→ℝ} (hm : (both w (B i) (C i)).Ok)
    (hB : ContinuousAt B i) (hC : ContinuousAt C i) : Motion (fun j=>both w (B j) (C j)) i := by
  let g := fun j=>both w (B j) (C j)
  have hp : ContinuousAt (fun j=>(g j).weight) i := by
    exact continuousAt_const.div ((continuousAt_const.add (continuousAt_const.mul hB)).mul
      (continuousAt_const.add (continuousAt_const.mul hC))) (mul_pos hm.mb hm.mc).ne'
  have hu : ContinuousAt (fun j=>(g j).u) i :=
    (continuousAt_const.sub ((hp.mul hB).mul hC)).div continuousAt_const hm.jp.ne'
  have ht : ContinuousAt (fun j=>(g j).t) i :=
    ((continuousAt_const.add (hu.mul continuousAt_const)).sub (hp.mul (hB.add hC))).div continuousAt_const hm.jp.ne'
  have hd : ContinuousAt (fun j=>(g j).d) i := continuousAt_const.sub hu
  have he : ContinuousAt (fun j=>(g j).e) i := ht.div hd hm.dp.ne'
  have ha : ContinuousAt (fun j=>(g j).a) i := (continuousAt_const.add (continuousAt_const.mul he)).mul
    (continuousAt_const.sub (continuousAt_const.mul he))
  have hδ : ContinuousAt (fun j=>(g j).delta) i := (continuousAt_const.mul he).sub (hu.mul continuousAt_const)
  have hb : ContinuousAt (fun j=>(g j).x (B j)) i :=
    (ha.mul hB).div (continuousAt_const.add (hB.mul he)) (hm.plus hm.b.1).ne'
  have hc : ContinuousAt (fun j=>(g j).x (C j)) i :=
    (ha.mul hC).div (continuousAt_const.add (hC.mul he)) (hm.plus hm.c.1).ne'
  have hv : ContinuousAt (fun j=>(g j).v) i := continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul he))
  have hA : ContinuousAt (fun j=>(g j).A) i := continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul he))
  have hk : ContinuousAt (fun j=>(g j).k) i := continuousAt_const.div hd hm.dp.ne'
  have hl : ContinuousAt (fun j=>(g j).bound) i :=
    (continuousAt_const.sub ((((continuousAt_const.mul ht).sub hu).mul continuousAt_const).mul continuousAt_const)).div
    (hd.add (continuousAt_const.mul ht)) (add_pos_of_pos_of_nonneg hm.dp (mul_nonneg hm.root.posA.le hm.tc)).ne'
  have hX : ContinuousAt (fun j=>(g j).X (g j).drop) i :=
    ha.mul ((hd.mul (continuousAt_const.min hl)).sub ((hu.mul continuousAt_const).mul continuousAt_const))
  refine ⟨⟨hk,hA,hb,hc,hv,?_⟩,hd,ha,hu,he,hδ⟩
  exact hX.sub (((((hk.add continuousAt_const).mul (hA.pow 2)).sub ((hk.mul (hb.add hc)).mul hA)).add ((hk.mul hb).mul hc)))

theorem Full.inactive (h : r.Full) (hb : r.b<r.w.B) (ht : 0<r.w.U₂ r.w.v)
    (ha : r.w.Left) (hn : ¬r.w.Right) : ¬r.progress.Active :=
  fun he=>hn (h.earlier (h.drop_pos ha) (min_le_left _ _) ht hb he)

theorem Full.link (h : r.Full) (hb : r.b<r.w.B) (ht : 0<r.w.U₂ r.w.v)
    (ha : r.w.Left) (hn : ¬r.w.Right) (hw : r.w.f∈U) : r.w.DualPath r.progress := by
  let g := fun t=>(r.toStep t).progress
  have hz : g 0=r.w := by
    have he : r.toStep 0=home r.w := by simp [toStep,home]
    rw [show g 0=(r.toStep 0).progress from rfl,he,rest h.root ha]
  have he : g 1=r.progress := by simp [g,toStep,both]
  have hv {t : ℝ} (ht : t∈Icc 0 1) : (g t).Roots := (step_full h ht).roots _
  have hc (t : ℝ) (ht : t∈Icc 0 1) : Data.Smooth g t :=
    (smooth (B:=fun j=>r.w.B+j*(r.b-r.w.B)) (C:=fun j=>r.w.C+j*(r.c-r.w.C))
      (step_full h ht).toOk (by fun_prop) (by fun_prop)).path
  have hh (t : ℝ) (hi : t∈Icc 0 1) : (g t).target∈TraceWall.locus (-1) 1 := by
    rcases hi.1.eq_or_lt with hu|hu
    · rw [←hu,hz]
      obtain ⟨hp,hr⟩ := h.root.left_needs ha
      exact h.root.wall (h.root.after_gate hp.le) (fun hc=>(regular_iff _).mp hw (.inr (.inr (.inr hc))))
        (by norm_num) one_ne_zero (by simpa using hr) (by simpa using ht.le)
    have hh := step_full h hi
    have hm : (r.toStep t).b<r.w.B := by
      dsimp [toStep,both];linarith only [mul_neg_of_pos_of_neg hu (sub_neg.mpr hb)]
    refine (hv hi).west_safe (hh.west_progress ha) (hh.rateE (hh.drop_pos ha) (min_le_left _ _) ht).le ?_
    exact fun N hN=>hh.inactive hm ht ha hn (.inr ⟨N,hN⟩)
  have hj := Data.arc zero_le_one hc (fun _ hi=>hv hi) hh
  rwa [hz,he] at hj
end Chambers.Skies.Trim