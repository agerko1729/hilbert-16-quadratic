import SkiesMiddleCoast261
import PoleConnection261

/-! At equality the invariant secant must carry an edge
between the finite saddle and the equator. In particular
both line tests vanish at a circuit using either equality. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Mast
open Chambers.Affine Chart Wheel Trine
variable {w : Data} (r : Mast w) (h : w.Roots) {N : Network w.f} (hn : N.Pivot w.q) {q : Space}
def normal (x : Space) := w.k*r.alt x-radial w.f x
theorem cnorm : Continuous r.normal := by unfold normal alt edge radial hom;fun_prop
include h
theorem saddle_normal (hq : q∈N.knots) (hw : 0<q.2) : 0<r.σ*r.normal q := by
  have hp : r.alt q=q.2*r.branch (affine q) := by unfold branch alt edge affine;dsimp;field_simp [hw.ne']
  have hr : radial w.f q=0 := by
    have ht := congrArg Prod.snd (N.isSaddle hq).2.1
    simp [compact,hw.ne'] at ht;exact ht
  unfold normal;rw [hr,sub_zero,hp,h.knot_id hq hw]
  linarith only [mul_pos (mul_pos h.posK hw) (r.branch_s h)]
include hn
theorem pole_normal {x : Plane} (he : (x,0)∈N.knots) (ha : r.arc (x,0)=0) :
    r.σ*r.normal (x,0)<0 ∧ r.σ*radial w.f (x,0)<0 := by
  have hy : 0<x.2 := h.rotQ (.inr ⟨_,hn,rfl⟩) (N.knot_mem he)
  have hx : x.1=w.B*r.a*x.2 := by simpa [arc,edge,sub_eq_zero] using ha
  have hu : r.σ*r.a<0 ∧ 0<r.σ*r.b := by
    rcases r.shape with ⟨ha,hb,hr⟩|⟨ha,hb,hr⟩ <;> simp [ha,hb,hr,h.v,h.posA]
  unfold normal alt edge;rw [height_rad h hn he];dsimp;rw [hx]
  have hb := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.posB hu.1) hy
  constructor
  · linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr h.k) hb,mul_pos (mul_pos (mul_pos h.posK h.hC) hu.2) hy]
  linarith only [hb]
theorem invariant (hd : r.δ=0) : N.Invariant r.arc r.normal := by
  refine ⟨fun _ _=>r.cArc.continuousAt,fun _ _=>r.cnorm.continuousAt,fun _ _ _ e=>r.cnorm.comp e.orbit.cont,?_,?_⟩
  · intro a b z e t;have hh := r.dArc h (e.orbit.ode t)
    rw [hd,zero_mul,add_zero] at hh;exact hh
  rintro ⟨x,t⟩ hx ha
  rcases (show 0≤t from (N.isSaddle hx).1.2).eq_or_lt with ht|ht
  · subst t;exact right_ne_zero_of_mul (r.pole_normal h hn hx ha).1.ne
  exact right_ne_zero_of_mul (r.saddle_normal h hx ht).ne'

theorem not_interior (hd : r.δ=0) (hw : N.Interior) : False := by
  have hf := r.invariant h hn hd
  have hz {q : Space} (hq : q∈N.knots) : r.arc q=0 := by
    have ht := hw _ (N.knot_mem hq)
    rw [r.finite q ht.ne',h.knot_id hq ht,r.fixed h,mul_zero]
  have hu {q : Space} (hq : q∈N.knots) := r.saddle_normal h hq (hw _ (N.knot_mem hq))
  obtain ⟨_,hq,hp⟩ := r.ray h (.inr ⟨N,hn,rfl⟩)
  rcases hq with hq|⟨a,b,z,e,t,rfl⟩
  · rw [hz hq,mul_zero] at hp;exact lt_irrefl _ hp
  have he := (hf.dichotomy e).resolve_left (fun hh=>right_ne_zero_of_mul hp.ne' (hh t))
  rcases r.one with hi|hi
  · have ht := ((hf.value _ e.right).tendsto.comp e.stop)
    rw [hz e.right] at ht
    have hp := hu e.right
    rw [hi,one_mul] at hp
    exact hp.not_ge (Barrier.goes_right (hf.ode _ _ _ e) ht ((hf.rate _ e.right).tendsto.comp e.stop) he)
  have ht := ((hf.value _ e.left).tendsto.comp e.start)
  rw [hz e.left] at ht
  have hp := hu e.left
  rw [hi,neg_one_mul,neg_pos] at hp
  exact hp.not_ge (Barrier.goes_left (hf.ode _ _ _ e) ht ((hf.rate _ e.left).tendsto.comp e.start) he)

theorem not_sea (hd : r.δ=0) (hw : ∀q∈N.knots,q.2=0) : False := by
  have hv : ¬N.Interior := by
    intro hi;obtain ⟨q,hq⟩ := N.inhabit;exact (hi q (N.knot_mem hq)).ne' (hw _ hq)
  obtain ⟨q,hq,hh⟩ := r.far h hn hv
  obtain ⟨x,hx,he⟩ := r.relation h hn hq hh
  rw [hd,zero_mul,zero_mul,add_zero] at he
  have he' := (mul_eq_zero.mp he).resolve_left (right_ne_zero_of_mul hx.ne)
  obtain ⟨⟨a,u⟩,⟨b,v⟩,z,e,_,hh⟩ := (r.invariant h hn hd).incident hq he'
  have ha : u=0 := hw _ e.left
  have hb : v=0 := hw _ e.right
  subst u;subst v
  have hl : r.arc (a,0)=0 := tendsto_nhds_unique ((r.cArc.tendsto _).comp e.start)
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun t=>(hh t).symm)))
  have hr : r.arc (b,0)=0 := tendsto_nhds_unique ((r.cArc.tendsto _).comp e.stop)
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun t=>(hh t).symm)))
  have hA := (r.pole_normal h hn e.left hl).2
  have hB := (r.pole_normal h hn e.right hr).2
  rcases N.height.dichotomy e with hw|hw
  · obtain ⟨hp,hq⟩ := Dulac.boundary_turn e hw
    exact (neg_of_mul_neg_left hA (pos_of_mul_pos_right (Equator.data (N.isSaddle e.left)).2.2.2 hp.le).le).not_gt
      (pos_of_mul_neg_left hB (neg_of_mul_pos_right (Equator.data (N.isSaddle e.right)).2.2.2 hq.le).le)
  obtain ⟨hp,hq⟩ := Network.pole_radial e rfl rfl (fun t=>(e.orbit.mem t).2.lt_of_ne' (hw t))
  exact (neg_of_mul_neg_left hB hq.le).not_gt (pos_of_mul_neg_left hA hp.le)

end Chambers.Skies.Median.Mast