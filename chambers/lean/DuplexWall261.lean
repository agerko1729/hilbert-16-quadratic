import DuplexExtract261
import TraceFrame261

/-! Place a wall with a strong upper mark and a weak lower
one into the reciprocal-root band. -/
open Set
noncomputable section
namespace Chambers.Duplex
open Chambers.Affine Chart Binest
open Offset (Raw)
variable {f : Coeff} {p : Raw} {m n : Plane} {d e : ℝ}

theorem rect_raw : Rect p.make := by simp [Rect,Raw.make]

theorem positive (h : Tests.Dual p m n) (hg : 0<p.g) (ht : 0<d*tr p.make m)
    (hw : tr p.make n=0) (he : e≠0) :
    ∃ w : Binest.Data, w.q=p.q ∧ w.Band w.right ∧ 0<d*w.slope ∧
      JoinedIn (TraceWall.locus d e) (p.make,m,n) (marks (w,w.right)) := by
  let f := p.make
  have hr : Rect f := rect_raw
  have hc : 0<f 6 := hg
  have hu := Chart.Pair.push_wrap hr hc.ne'
  have hM : 0<determinant (Chart.Pair.unscale f) := by simpa [determinant,wedge,Chart.Pair.unscale] using hc
  obtain ⟨x,hx⟩ := hu.conjugacy.map.surjective m
  change act (Chart.Pair.unscale f) x+0=m at hx
  obtain ⟨y,hy⟩ := hu.conjugacy.map.surjective n
  change act (Chart.Pair.unscale f) y+0=n at hy
  have ha := h.top.push hu.inverse
  have hb := h.bottom.push hu.inverse
  have h₁ : 0 < x.2 := by
    have hm := h.hi
    rw [←hx] at hm
    simp [Chart.Pair.unscale,act] at hm
    exact pos_of_mul_pos_right hm hc.le
  have h₂ : y.2 < 0 := by
    have hm := h.lo
    rw [←hy] at hm
    simp [Chart.Pair.unscale,act] at hm
    exact neg_of_mul_neg_right hm hc.le
  rw [←hx,act_add,inv_act _ _ hu.nonsingular] at ha
  rw [←hy,act_add,inv_act _ _ hu.nonsingular] at hb
  simp only [add_neg_cancel_right] at ha hb
  have hN : 0<(raw (Chart.Pair.wrap f)).N := by
    change 0<p.B*p.g*(1+2*p.q)*1
    have hh := h.offset
    unfold Raw.N at hh;linarith only [hh]
  have hs : Shape f := h.range
  obtain ⟨w,t,hb,hw',hx',hy'⟩ := extract_pair ha hb h₁ h₂ hN
    (by simp [Chart.Pair.wrap,Rect,rect]) (shape_wrap hs hc.ne') rfl
  have hq : w.q=p.q := congrArg (fun z : Coeff => z 3) hw'.symm
  rw [hw'] at hu
  rw [hx'] at hx
  rw [hy'] at hy
  change 0<d*tr f m at ht
  change tr f n=0 at hw
  rw [←hx,(hu.eigenvalues _).1] at ht
  rw [←hy,(hu.eigenvalues _).1] at hw
  have heq : t=w.right := by
    rw [w.rateR hb.valid.roots.B.ne'] at hw
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hw).resolve_right hb.valid.roots.B.ne')).symm
  subst t
  have hh := lt_of_le_of_ne hb.traces.1 (Ne.symm (mul_ne_zero hb.valid.slope_ne (right_ne_zero_of_mul ht.ne')))
  have hd : 0 < d*w.slope :=
    pos_of_mul_pos_left (show 0<d*w.slope*(tr (w.F w.right) w.a)^2 by linarith only [mul_pos ht hh]) (sq_nonneg _)
  have hv := hb.paired (left_ne_zero_of_mul ht.ne') he ht.le (by rw [hw,mul_zero])
  change TraceWall.Wall (w.F w.right) w.a w.b d e at hv
  have hj := (hv.path hu hM).symm
  rw [hx,hy] at hj
  exact ⟨w,hq,hb,hd,hj⟩

def clockX (x : TraceWall.S) : TraceWall.S :=
  (change Tests.mx 0 (-x.1),Tests.X x.2.1,Tests.X x.2.2)
theorem mx_ne : determinant Tests.mx ≠ 0 := by norm_num [Tests.mx,determinant,wedge]
theorem clockX_cont : Continuous clockX :=
  (change_cont continuous_const continuous_const continuous_fst.neg (fun _ => mx_ne)).prodMk
    (by unfold Tests.X;fun_prop)
theorem clockX_raw (p : Raw) (m n : Plane) :
    clockX (p.make,m,n) = ((Tests.right p).make,Tests.X m,Tests.X n) := by
  unfold clockX; dsimp only
  rw [(change_spec _ _ _ mx_ne).unique (Tests.map_right p)]
theorem clockX_join {x y : TraceWall.S} (h : JoinedIn (TraceWall.locus d e) x y) :
    JoinedIn (TraceWall.locus (-d) (-e)) (clockX x) (clockX y) := by
  apply (h.map clockX_cont.continuousOn).mono
  rintro _ ⟨⟨f,m,n⟩,h,rfl⟩
  change TraceWall.Wall f m n d e at h
  change TraceWall.Wall _ _ _ _ _
  simpa only [clockX,Tests.mx_formula] using h.rev.push (change_spec Tests.mx 0 (-f) mx_ne)
end Chambers.Duplex