import SingleCabin261
import SingleDiagonal261
open Set
noncomputable section
namespace Chambers.Twin.Branch.Mixed.Port.Cabin
open Chambers.Affine
variable {a : Pair} {w : Flank.Well} {c : ℝ} {N : Matrix2} {s : Plane}

theorem diagonals (h : Cabin (a.form (-a.β)) w c N s) (ha : a.Good) :
    ∃d,0<d ∧ w.link=a.stretch c d := by
  let M := w.axes w.seed
  have hj := h.wide.sec_pair h.clear
  have he := h.frame.comp hj.inverse
  rw [←w.pin_link] at he
  have hm (p : Plane) (hp : act N p+s=act M p+w.middle) :
      act (compose (inv M) N) p+(act (inv M) s+ -act (inv M) w.middle)=p := by
    rw [act_comp,←add_assoc,←act_add,hp,act_add,inv_act M p hj.nonsingular,add_neg_cancel_right]
  exact Pair.rigid he h.pos ha (h.wide.twin_good w.seed)
    (hm _ (h.mark.trans h.wide.ear_base.symm)) (hm _ (h.other.trans h.wide.ear_other.symm))

theorem inlet (h : Cabin (a.form (-a.β)) w c N s) (ha : a.Good) (hb : 0<a.β) (hf : a.quantity<0) :
    w.Inlet := by
  obtain ⟨d,hd,he⟩ := h.diagonals ha
  refine ⟨h.wide,h.clear,?_,h.wide.focal.mp ?_⟩
  · have hn : 0<w.link.β := by rw [he];exact mul_pos h.pos hb
    exact pos_of_mul_pos_right hn h.wide.step.le
  have hh := (Pair.negative_iff ha).mpr hf
  have hi : w.link.criterion<0 := by
    rw [he,Pair.stretch_criterion a c d hd.ne']
    exact mul_neg_of_pos_of_neg (div_pos (sq_pos_of_pos h.pos) hd) hh
  exact (Pair.negative_iff (h.wide.twin_good _)).mp hi

theorem carry (h : Cabin (a.form (-a.β)) w c N s) (ha : a.Good)
    (hh : a.ride 1 (-a.β)∈Pair.mixed) : JoinedIn Pair.mixed (a.ride 1 (-a.β)) w.boat := by
  obtain ⟨d,hd,he⟩ := h.diagonals ha
  change TraceWall.Wall (a.form (-a.β)) (1,0) (-1,0) 1 (-1) at hh
  have hv := hh.dial h.pos
  have hp := Pair.stretch_frame hd.ne' a c (-a.β)
  have hf := (hh.stretch h.pos).path hp (by simpa [Pair.diag,determinant,wedge] using hd)
  have h' := hv.trans hf
  change JoinedIn (TraceWall.locus 1 (-1)) (a.form (-a.β),(1,0),(-1,0)) (w.link.form (-w.link.β),(1,0),(-1,0))
  rw [he]
  simpa [act,Pair.diag,Pair.stretch] using h'

theorem strict {f : Coeff} (h : Cabin f w c N s) (hi : w.Inlet) (hf : Pair.Strict f (1,0)) :
    w.Stream := by
  have hm (z:Plane) (hz : vel (w.F w.seed) z=0) (hn : z≠w.M) : 0<tr (w.F w.seed) z := by
    obtain ⟨q,rfl⟩ := Wheel.surj_frame h.frame z
    have hv : vel (-w.F w.seed) (act N q+s)=0 := by rw [Node.neg_vel,hz,neg_zero]
    have ht := hf q ((TraceWall.origin_scale h.pos.ne').mp ((Wheel.frame_zeros h.frame _).mp hv))
      (fun e => hn (by rw [e,h.mark]))
    have he := (h.frame.eigenvalues q).1
    rw [Node.neg_tr,smul_tr] at he
    exact neg_neg_iff_pos.mp (he.symm ▸ mul_neg_of_pos_of_neg h.pos ht)
  have hs (x:ℝ) (hx : x≠1) : w.pole x≠w.M := by
    intro he
    exact hx (inv_injective (congrArg Prod.snd he))
  refine ⟨hi,hm _ ?_ (hs _ hi.right.ne'),.inl (hm _ ?_ (hs _ ((neg_neg_of_pos (hi.left.trans hi.lower)).trans zero_lt_one).ne))⟩
  · rw [←w.cord.2.2.1]
    exact Flank.zero hi.unit (w.data.poles h.wide.roots _).2.2.1
  rw [←w.cord.2.2.2]
  exact Flank.zero hi.unit (w.data.poles h.wide.roots _).2.2.2
end Chambers.Twin.Branch.Mixed.Port.Cabin