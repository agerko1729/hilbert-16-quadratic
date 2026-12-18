import SingleResidue261
open Set
noncomputable section
namespace Chambers.Tests.Dual
open FourCycles Chambers.Affine Wheel
open Offset (Raw)
variable {p : Raw} {m n : Plane}

theorem angular_left (u : Dual p m n) (hq : p.q<0) (ht : tr p.make m<0) :
    ∃ z,vel p.make z=0 ∧ z≠n ∧ 0<tr p.make z := by
  have ha := (u.range.resolve_right fun h => hq.not_gt h.1).2
  obtain ⟨w⟩ := roots u.offset
  have hh : w.params.oneDirection := by
    refine ⟨div_pos w.hr w.hs,.inl hq,?_,?_⟩
    · intro e
      change p.q = -(1/2) at e
      have h : 1+2*p.q ≠ 0 := w.P_ne
      apply h; linarith
    change 1+4*(1-p.q)*(p.C/p.B^2)<0
    have hB : p.B ≠ 0 := w.B_ne
    rw [show 1+4*(1-p.q)*(p.C/p.B^2) = (p.B^2+4*(1-p.q)*p.C)/p.B^2 by field_simp]
    exact div_neg_of_neg_of_pos ha (sq_pos_of_ne_zero hB)

  have he := u.top.zero
  have hs := u.top.showUp
  have hv : (chart p).field.trace m<0 := by rw [←spec,field_trace];exact ht
  rw [←field_eval,spec] at he
  rw [spec] at hs
  have hg : w.params.field.trace (w.change.map m)≠0 := by
    rw [Roots.scalar];exact mul_ne_zero w.change.nz hv.ne
  obtain ⟨k,hk,hy,hz⟩ := residual hh hq (w.change.equilibrium he) (Roots.mot w u.hi)
    hg (hs.map w.change (Roots.scalar w m))
  obtain ⟨z,rfl⟩ := w.change.map.surjective k
  have he' := w.change.symm.equilibrium hk
  change (chart p).field.eval (w.change.map.symm (w.change.map z))=0 at he'
  rw [Homeomorph.symm_apply_apply,←Tests.spec,field_eval] at he'
  refine ⟨z,he',fun e => ((Roots.neg w u.lo).not_gt (e ▸ hy)),?_⟩
  rw [Roots.scalar,Roots.scalar,mul_mul_mul_comm,←pow_two] at hz
  have hd := neg_of_mul_neg_right hz (sq_nonneg _)
  rw [←spec,field_trace,field_trace] at hd
  exact pos_of_mul_neg_left hd ht.le

theorem angular_right (u : Dual p m n) (hq : p.q<0) (ht : tr p.make n<0) :
    ∃ z,vel p.make z=0 ∧ z≠m ∧ 0<tr p.make z := by
  obtain ⟨z,hz,hn,hp⟩ := u.lower.angular_left hq (by rwa [down_trace])
  obtain ⟨w,rfl⟩ := surj_frame (map_down p) z
  rw [my_formula] at hn
  exact ⟨w,(frame_zeros (map_down p) _).mp hz,fun e => hn (by rw [e]),
    ((map_down p).eigenvalues _).1 ▸ hp⟩
end Chambers.Tests.Dual
namespace Chambers.Duplex
open Chambers.Affine Wheel
open Node.Elliptic (direct_tags degree_zero)
variable {f : Coeff} {m n : Plane}
theorem surplus (a : Tests.At f m) (b : Tests.At f n) (hm : m≠n)
    (hi : ¬badInfinity f) (hl : leadingTag f=0) (ha : angularTag f=1) (ht : tr f n<0) :
    ∃z,vel f z=0 ∧ z≠m ∧ 0<tr f z := by
  obtain ⟨M,u,p,hM,h,hp⟩ := display a b hm hi hl (.inr ht.ne)
  obtain ⟨hl',ht'⟩ := direct_tags h hi hM
  have hr : Chart.Rect p.make := by simp [Chart.Rect,Offset.Raw.make]
  have hj : p.q<0 ∨ 1<p.q :=
    (degree_zero hr (Frames.transport h hi) (hl'.symm.trans hl) (ht'.symm.trans ha)).1
  have hq : p.q<0 := by
    have hv : Tests.limits p := hp.elim (·.range) (·.range)
    rcases hv with hv|hv
    · exact hv.1
    rcases hj with hj|hj
    · exact hj
    exact (hj.not_gt hv.2.1).elim
  have ht' := (h.eigenvalues n).1.symm ▸ ht
  obtain ⟨z,hz,hn,hz'⟩ := hp.elim (fun hp => hp.angular_right hq ht') (fun hp => hp.angular_left hq ht')
  obtain ⟨w,rfl⟩ := surj_frame h z
  exact ⟨w,(frame_zeros h _).mp hz,fun e => hn (by rw [e]),(h.eigenvalues _).1 ▸ hz'⟩
end Chambers.Duplex