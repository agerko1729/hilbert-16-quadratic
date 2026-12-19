import AscendDuneDry261
import AscendDuneShore261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

theorem Sound.live {u : Site} (h : Sound u) : u.emit∈U :=
  (regular_iff _).mpr (by
    rintro (hh|hh|hh|hh)
    · exact h.finite hh
    · exact h.toCanvas.infinity hh
    · exact h.neutral hh
    exact h.toCanvas.clear h.pure h.first h.last hh)

namespace Shore
variable (w : Shore) {v t y : ℝ} {z : Plane}

def Safe (v t : ℝ) := w.c<v ∧ 0≤t ∧ 1+t<w.c ∧
  (∀y,0<y→0<w.test v t y) ∧ (t=0→(w.M+w.c)^2<4*w.M*v)

theorem nonzero (h : w.Safe v t) (he : vel (w.site v t).emit z=0) : z.2≠0 := by
  intro hz
  have ha := congrArg Prod.snd he
  have hb := congrArg Prod.fst he
  simp only [Site.eval,Prod.fst_zero,Prod.snd_zero,hz,zero_mul,mul_zero,zero_add,add_zero] at ha hb
  change -w.s^2*t=0 at ha
  have hf : t=0 := (mul_eq_zero.mp ha).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ w.size.ne'))
  have hc := mul_lt_mul_of_pos_left (h.2.2.2.2 hf) (sq_pos_of_pos w.size)
  change z.1*(z.1+w.s*(w.M-2*v+w.c))+w.s^2*v*(v-w.c)=0 at hb
  linarith only [hb,hc,sq_nonneg (2*z.1+w.s*(w.M-2*v+w.c))]

theorem grad_pos (ht : 0≤t) (hy : y<0) : 0<w.grad t y := by
  have hh := sub_pos.mpr w.big
  have he : 0<w.N*w.c+w.H-2+t := by linarith only [lt_mul_of_one_lt_right w.pos w.trace,w.ver,hh,ht]
  have hg := div_nonneg (mul_nonneg he.le ht) (sq_nonneg y)
  have hk : 2*t^2/y^3≤0 := div_nonpos_of_nonneg_of_nonpos (by positivity) (by
    rw [show y^3=y*y^2 by ring];exact mul_nonpos_of_nonpos_of_nonneg hy.le (sq_nonneg y))
  exact div_pos (by linarith only [hh,hg,hk]) w.pos

theorem below (h : w.Safe v t) (hy : y<0) (he : w.test v t y=0) :
    0<det (w.site v t).emit (w.row v t y) ∧ east (w.row v t y).swap := by
  have hb : 0<w.H-1-t/y := by
    linarith only [w.big,div_nonpos_of_nonneg_of_nonpos h.2.1 hy.le]
  have ha : 0<1+t/y := by
    by_contra! hn
    have hv := mul_nonneg_of_nonpos_of_nonpos (show (w.H-1-t/y)*(y-1)≤0 from mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith)) hn
    unfold test at he
    linarith only [he,mul_nonpos_of_nonpos_of_nonneg hn (zero_lt_one.trans w.trace).le,
      mul_pos (zero_lt_one.trans w.big) ((zero_lt_one.trans w.trace).trans h.1),div_nonneg hv w.pos.le]
  have hx : w.line v t y<0 := by
    rw [w.glue] at he
    exact neg_of_mul_neg_right (by linarith only [he,mul_pos ha (sub_pos.mpr h.1)]) hb.le
  refine ⟨?_,mul_pos_of_neg_of_neg (neg_neg_of_pos w.size) hy,mul_neg_of_pos_of_neg w.size hx⟩
  rw [w.det_row hy.ne,he,zero_add]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sq_pos_of_pos w.size) hy)
    (mul_neg_of_neg_of_pos (by linarith) (w.grad_pos h.2.1 hy))

theorem sound (h : w.Safe v t) : Sound (w.site v t) := by
  have hv := (zero_lt_one.trans w.trace).trans h.1
  have ha : 0<(w.site v t).a := mul_pos (mul_pos (sq_pos_of_pos w.size) hv) (sub_pos.mpr h.1)
  have hb : (w.site v t).b≤0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg w.s)) h.2.1
  have hm : east (w.mark v) := ⟨mul_pos w.size hv,neg_neg_of_pos w.size⟩
  have ht : 0<tr (w.site v t).emit (w.mark v) := by
    rw [w.trace_center]; exact mul_pos w.size (by linarith only [h.2.2.1])
  have he (z : Plane) (hz : vel (w.site v t).emit z=0) :
      0<det (w.site v t).emit z ∧ 0<tr (w.site v t).emit z ∧ (east z ∨ east z.swap) := by
    obtain ⟨y,hy,rfl,hc|hc⟩ := w.phase hz (w.nonzero h hz)
    · subst y
      refine ⟨?_,by rw [w.head];exact ht,.inl (by rw [w.head];exact hm)⟩
      rw [w.det_row one_ne_zero,sub_self,zero_mul,add_zero,mul_one]
      exact mul_pos (sq_pos_of_pos w.size) (h.2.2.2.1 _ zero_lt_one)
    have hl := hy.lt_or_gt.resolve_right fun hn=>(h.2.2.2.1 _ hn).ne' hc
    obtain ⟨hd,hx⟩ := w.below h hl hc
    have hh := w.canvas v t
    exact ⟨hd,(ht.trans (hh.increase hm (w.center v t) ha hb)).trans (hh.decrease hx.2 hx.1 hz ha hb),.inr hx⟩
  exact ⟨w.canvas v t,fun z h=>(he z h).1,ha,hb,fun z h=>(he z h).2⟩
end Shore
end Chambers.Ascend.Dune
