import OvalBlock261
import OvalPair261

/-! The sink pair can move to any parameter short of zero trace.
    Any prospective neutral would exclude all orbits just to its left. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Fact.Shape
open Chambers.Affine (sizes)
variable {u : Shape} {a b t : ℝ}
def c (u : Shape) := 1+2*u.q

theorem large (hw : Wing (u.curve b) M) : 2*u.c<u.d := by
  obtain ⟨w⟩ := hw.roots
  have hs : w.s<1 := hw.right w
  have hr := w.hrs.trans hs
  have hy := w.hr.trans w.hrs
  have ha := w.sum
  have hb := w.prod
  change u.d= -b*(w.r+w.s) at ha
  change u.c*1= -b*w.r*w.s at hb
  have h₁ : 2*w.r*w.s<w.r+w.s := by
    linarith only [mul_lt_mul_of_pos_left hs w.hr,mul_lt_mul_of_pos_left hr hy]
  have h₂ : 0< -b := neg_pos.mpr hw.west
  linarith only [mul_lt_mul_of_pos_left h₁ h₂,ha,hb]

structure Shelter (u : Shape) : Prop extends u.Base where
  upper : 2*u.c<u.d
  valid : u.start^2<u.width

theorem Shelter.rate (h : u.Shelter) : 0<u.c := by unfold c;linarith only [h.lo]
theorem Shelter.first (h : u.Shelter) : u.start<0 := by
  change u.c-u.d<0
  linarith only [h.rate,h.upper]
theorem Shelter.last (h : u.Shelter) : 0<u.stop :=
  mul_pos h.right (add_pos (by linarith only [h.upper,h.rate]) (mul_pos h.rate h.right))

structure Stack (u : Shape) (a : ℝ) : Prop extends u.Shelter where
  west : a<u.start
  fits : a^2<u.width
  occupied : Carries (u.curve a) M

theorem stack_of_pair (h : u.Base) (hw : a^2<u.width) (hf : u.F a∈U)
    (hs : sizes (u.F a) M=(2,2)) : u.Stack a := by
  have he := h.ends hw
  obtain ⟨hm,hb⟩ := he.two_only hf hs
  have hr := (he.opposed_two hf hs).1
  have hl := large (he.wing hb hm hr)
  have ha : a<u.start := by rw [tm] at hm;exact sub_neg.mp hm
  have hc : 0<u.c := by unfold c;linarith only [h.lo]
  have hv : u.start<0 := by change u.c-u.d<0;linarith only [hl,hc]
  have hw' : u.start^2 < u.width := by
    exact (sq_le_sq.mpr (by rw [abs_of_neg hv,abs_of_neg (ha.trans hv)];exact neg_le_neg ha.le)).trans_lt hw
  exact ⟨⟨h,hl,hw'⟩,ha,hw,hr⟩

theorem Shelter.south (h : u.Shelter) (hb : b≤u.start) : 0<tr (u.F b) u.N := by
  rw [F,tn _ _ h.right.ne']
  exact div_pos (sub_pos.mpr ((hb.trans_lt h.first).trans h.last)) h.right
theorem north (u : Shape) (hb : b<u.start) : tr (u.F b) M<0 := by
  rw [F,tm];exact sub_neg.mpr hb

theorem Stack.fit (h : u.Stack a) (hb : b∈Icc a u.start) : b^2<u.width := by
  have hi := h.toShelter.first
  apply lt_of_le_of_lt _ h.fits
  apply sq_le_sq.mpr
  rw [abs_of_neg (hb.2.trans_lt hi),abs_of_neg (h.west.trans hi)]
  exact neg_le_neg hb.1

theorem Stack.extend (h : u.Stack a) (hb : b∈Ico a u.start) : u.Stack b := by
  refine ⟨h.toShelter,hb.2,h.fit ⟨hb.1,hb.2.le⟩,?_⟩
  by_contra! ho
  let p := fun t => opp (u.curve t)
  have hc : Continuous (fun t => (p t).make) := by unfold p opp curve Offset.Raw.make;fun_prop
  have hs (x t : ℝ) : p (x+t)=shear (p x) t := by unfold p;rw [slide,opp_shear]
  have he (t : ℝ) (ht : t∈Icc a b) : Ends (p t) (-u.N) (-M) :=
    (h.toBase.ends (h.fit ⟨ht.1,ht.2.trans hb.2.le⟩)).opp
  have hn (t : ℝ) (ht : t∈Icc a b) : 0<tr (p t).make (-M) := by
    rw [show p t=opp (u.curve t) from rfl,opp_tr]
    exact neg_pos.mpr (u.north (ht.2.trans_lt hb.2))
  exact no_last hc hs he hn (fun e => ho (carries_opp.mp e)) _ ⟨le_rfl,hb.1⟩ h.occupied.opp

theorem Stack.wing (h : u.Stack a) : Wing (u.curve a) M :=
  (h.toBase.ends h.fits).wing (h.west.trans h.toShelter.first) (u.north h.west) h.occupied

theorem Stack.clean (h : u.Stack a) (hb : b∈Ioo a u.start) : u.F b∈U := by
  have h' := h.extend ⟨hb.1.le,hb.2⟩
  have he := h'.toBase.ends h'.fits
  have hm := u.north hb.2
  have hn := h.toShelter.south hb.2.le
  apply he.regular hm.ne hn.ne'
  intro hc
  obtain ⟨t,ht,hv⟩ := ((show ∀ᶠ t in 𝓝[<] (0:ℝ), t∈Ioo (a-b) 0 from
    Ioo_mem_nhdsLT (sub_neg.mpr hb.1)).and (he.no_left h'.wing.west hm hn.ne' h'.occupied hc)).exists
  rw [←slide] at hv
  apply hv
  exact (h.extend (b:=b+t) ⟨by linarith only [ht.1],by linarith only [ht.2,hb.2]⟩).occupied

theorem Stack.join (h : u.Stack a) (hr : u.F a∈U) (hb : b∈Ico a u.start) :
    JoinedIn U (u.F a) (u.F b) := by
  apply u.along hb.1
  intro t ht
  rcases ht.1.eq_or_lt with rfl|hv
  · exact hr
  exact h.clean ⟨hv,ht.2.trans_lt hb.2⟩
end Chambers.Fence.Fact.Shape
