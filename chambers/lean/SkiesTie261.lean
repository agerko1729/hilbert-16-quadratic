import SkiesFlow261
import RootsPath261

/-! Paths on marked trace walls. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Skies FourRoots
variable {w : Data} {g : ℝ → Data} {s t a b : ℝ}

structure Smooth (g : ℝ → Data) (u : ℝ) : Prop where
  k : ContinuousAt (fun t => (g t).k) u
  A : ContinuousAt (fun t => (g t).A) u
  B : ContinuousAt (fun t => (g t).B) u
  C : ContinuousAt (fun t => (g t).C) u
  v : ContinuousAt (fun t => (g t).v) u
  d : ContinuousAt (fun t => (g t).d) u

theorem Smooth.ct (h : Smooth g t) (hr : (g t).Roots) : ContinuousAt (fun t=>(g t).target) t := by
  have hf : Row.Motion (fun t=>(g t).row 1) t := ⟨h.k,continuousAt_const,h.A.neg,h.B.neg,h.C.neg,h.v⟩
  obtain ⟨hk,hA,hB,hC,hv,hd⟩ := h
  have hc : ContinuousAt (fun t=>(g t).f) t := by
    refine hf.shift (u:=fun t=>(g t).m/1) one_ne_zero ?_
    unfold m N;fun_prop
  have hp : ContinuousAt (fun t=>(g t).p) t := by
    simp only [pole];exact hA.neg.prodMk (continuousAt_const.div hA hr.posA.ne')
  have hu : ContinuousAt (fun t=>(g t).r) t := by
    simp only [mark];exact hv.prodMk (continuousAt_const.div hv hr.v.ne')
  exact hc.prodMk (hp.prodMk hu)

theorem arc (hst : s≤t) (hm : ∀u∈Icc s t,Smooth g u)
    (hr : ∀u∈Icc s t,(g u).Roots) (hv : ∀u∈Icc s t,(g u).target∈TraceWall.locus a b) :
    JoinedIn (TraceWall.locus a b) (g s).target (g t).target := by
  have hu : JoinedIn (Icc s t) s t :=
    ((convex_Icc s t : Convex ℝ (Icc s t)).isPathConnected ⟨s,le_rfl,hst⟩).joinedIn s ⟨le_rfl,hst⟩ t ⟨hst,le_rfl⟩
  exact (hu.map (f:=fun u=>(g u).target) (fun u hx=>((hm u hx).ct (hr u hx)).continuousWithinAt)).mono
    (by rintro _ ⟨u,hx,rfl⟩;exact hv u hx)

def shiftBal (w : Data) := w.k*(w.B+w.C)/(w.k+1)
def fromE (w : Data) (x : ℝ) := {w with A:=x,d:=0}
def fromW (w : Data) (x : ℝ) := {w with v:=x,d:=({w with v:=x} : Data).bal}
def DualPath (w u : Data) := JoinedIn (TraceWall.locus (-1) 1) w.target u.target
def Tie (w : Data) := w.Roots ∧ w.d=0 ∧ w.bal=0

theorem fromW_rate (w : Data) (x : ℝ) : (w.fromW x).U₂ (w.fromW x).v=0 := by
  rw [balance];exact sub_self _

namespace Roots
variable (h : w.Roots)
include h

theorem hk : 0<w.k+1 := add_pos h.posK zero_lt_one
theorem factBal : w.bal = (w.A+w.v)*(w.k+1)*(w.v+w.shiftBal-w.A) := by
  unfold bal shiftBal;field_simp [h.hk.ne'];ring
theorem posBal : 0<(w.A+w.v)*(w.k+1) := mul_pos (add_pos h.posA h.v) h.hk
theorem alongE (ht : w.A≤t) : (w.fromE t).Roots := ⟨h.k,h.hA.trans_le ht,h.hB,h.hC,h.v⟩
theorem alongW (ht : w.v≤t) : (w.fromW t).Roots := ⟨h.k,h.hA,h.hB,h.hC,h.v.trans_le ht⟩

theorem tie_east (ha : w.d=0) (hr : w.Right) : ∃u,u.Tie ∧ w.DualPath u := by
  have hb := (h.right_needs hr).2
  rcases hb.eq_or_lt with hb|hb
  · refine ⟨w,⟨h,ha,?_⟩,.refl (h.dual_wall (h.weak_west ha) hr)⟩
    rw [w.balance,ha,sub_zero] at hb;exact hb.symm
  let v := w.v+w.shiftBal
  have hv : w.A≤v := by
    have hu := hb
    rw [w.balance,ha,sub_zero,h.factBal] at hu
    exact (sub_pos.mp (pos_of_mul_pos_right hu h.posBal.le)).le
  have he (t : ℝ) (ht : w.A≤t) :
      (w.fromE t).bal = (t+w.v)*(w.k+1)*(v-t) := (h.alongE ht).factBal
  have hx : (w.fromE v).Tie := ⟨h.alongE hv,rfl,by rw [he v hv,sub_self,mul_zero]⟩
  have hp : (w.fromE w.A).DualPath (w.fromE v) := by
    refine arc hv (fun t _=>?_) (fun t ht=>h.alongE ht.1) ?_
    · constructor <;> unfold fromE <;> fun_prop
    intro t ht
    have g := h.alongE ht.1
    apply g.dual_wall (g.weak_west rfl)
    apply h.slide_east g ha rfl ht.1 rfl hr hb
    rw [balance,he t ht.1,show (w.fromE t).d=0 from rfl,sub_zero]
    exact mul_nonneg g.posBal.le (sub_nonneg.mpr ht.2)
  rw [show w.fromE w.A=w by unfold fromE;rw [←ha]] at hp
  exact ⟨_,hx,hp⟩

theorem tie_west (ha : w.U₂ w.v=0) (hr : w.Left) : ∃u,u.Tie ∧ w.DualPath u := by
  have hb := (h.left_needs hr).2
  have hd : w.d=w.bal := by rw [w.balance] at ha;linarith only [ha]
  rcases hb.eq_or_lt with hb|hb
  · exact ⟨w,⟨h,hb,hd.symm.trans hb⟩,.refl (h.dual_wall hr (h.weak_east ha))⟩
  let v := w.A-w.shiftBal
  have hv : w.v≤v := by
    have hu := hb
    rw [hd,h.factBal] at hu
    unfold v;linarith only [neg_of_mul_neg_right hu h.posBal.le]
  have he (t : ℝ) (ht : w.v≤t) :
      (w.fromW t).bal = (w.A+t)*(w.k+1)*(t-v) := by
    rw [(h.alongW ht).factBal];unfold v fromW shiftBal;ring
  have he' (t : ℝ) : (w.fromW t).d=(w.fromW t).bal := rfl
  have hj : (w.fromW v).bal=0 := by rw [he v hv,sub_self,mul_zero]
  have hx : (w.fromW v).Tie := ⟨h.alongW hv,(he' _).trans hj,hj⟩
  have hp : (w.fromW w.v).DualPath (w.fromW v) := by
    refine arc hv (fun t _=>?_) (fun t ht=>h.alongW ht.1) ?_
    · constructor <;> unfold fromW bal <;> fun_prop
    intro t ht
    have g := h.alongW ht.1
    apply g.dual_wall _ (g.weak_east (w.fromW_rate t))
    apply h.slide_west g ha (w.fromW_rate t) ht.1 rfl hr hb
    rw [he' t,he t ht.1]
    exact mul_nonpos_of_nonneg_of_nonpos g.posBal.le (sub_nonpos.mpr ht.2)
  rw [show w.fromW w.v=w by change {w with d:=w.bal}=w;rw [←hd]] at hp
  exact ⟨_,hx,hp⟩

end Roots
end Chambers.Trine.Data