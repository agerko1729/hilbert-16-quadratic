import OvalFactor261
import HyperNear261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Fact.Shape
variable {u : Shape} {a b : ℝ}

def F (u : Shape) (b : ℝ) := (u.curve b).make
structure Strip (u : Shape) (b : ℝ) : Prop extends u.Base where
  fits : b^2<u.width
  first : u.start<b
  last : b<u.stop

theorem Strip.ends (h : u.Strip b) : Ends (u.curve b) M u.N := h.toBase.ends h.fits
theorem Strip.tm (h : u.Strip b) : 0<tr (u.F b) M := by rw [F,Shape.tm];exact sub_pos.mpr h.first
theorem Strip.tn (h : u.Strip b) : 0<tr (u.F b) u.N := by
  rw [F,Shape.tn u b h.right.ne']
  exact div_pos (sub_pos.mpr h.last) h.right
theorem Strip.pos_stop (h : u.Strip b) : 0<u.stop := by
  have he : u.stop-u.start=(1+u.D)*(u.d+(1+2*u.q)*(u.D-1)) := by unfold stop start;ring
  have hn := sub_pos.mpr (h.first.trans h.last)
  rw [he] at hn
  have hv := pos_of_mul_pos_right hn (show 0 ≤ 1+u.D by linarith only [h.right])
  exact mul_pos h.right (by linarith only [hv,h.lo])

theorem Strip.small (h : u.Strip b) {t : ℝ} (ht : u.start<t) (hb : t<u.stop)
    (hx : |t| ≤ |b|) : u.Strip t :=
  ⟨h.toBase,(sq_le_sq.mpr hx).trans_lt h.fits,ht,hb⟩

def Alone (u : Shape) (b : ℝ) := ¬Carries (u.curve b) u.N
theorem Strip.left (h : u.Strip b) (hb : b≤0) : u.Alone b := h.ends.negative hb h.tm.le
theorem Strip.reg (h : u.Strip b) (hb : b≠0) (hl : u.Alone b) : u.F b∈U :=
  h.ends.clean_one hb h.tm h.tn hl

theorem along (u : Shape) (h : a≤b) (hr : ∀ t∈Icc a b,u.F t∈U) : JoinedIn U (u.F a) (u.F b) := by
  have hc := ((convex_Icc (𝕜:=ℝ) a b).isPathConnected ⟨a,le_rfl,h⟩).image' u.cont.continuousOn
  have hj := hc.joinedIn (u.F a) (mem_image_of_mem _ (left_mem_Icc.mpr h))
    (u.F b) (mem_image_of_mem _ (right_mem_Icc.mpr h))
  exact hj.mono (by rintro _ ⟨t,ht,rfl⟩;exact hr _ ht)

theorem Strip.down (h : u.Strip b) (ha : u.edge<a) (hab : a≤b) (hz : u.Alone b) :
    JoinedIn U (u.F a) (u.F b) := by
  have h₀ := (le_max_left 0 u.start).trans_lt ha
  have h₁ := (le_max_right 0 u.start).trans_lt ha
  have hs (t : ℝ) (ht : t∈Icc a b) : u.Strip t := h.small (h₁.trans_le ht.1) (ht.2.trans_lt h.last)
    (by rw [abs_of_pos (h₀.trans_le ht.1),abs_of_pos (h₀.trans_le hab)];exact ht.2)
  have hn := no_last u.cont u.slide (fun t ht => (hs t ht).ends) (fun t ht => (hs t ht).tn) hz
  exact u.along hab (fun t ht => (hs t ht).reg (h₀.trans_le ht.1).ne' (hn t ht))

theorem Strip.up (h : u.Strip a) (hb : b<0) (hab : a≤b) : JoinedIn U (u.F a) (u.F b) := by
  apply u.along hab
  intro t ht
  have hp := ht.2.trans_lt hb
  have hs := h.small (h.first.trans_le ht.1) (hp.trans h.pos_stop)
    (by rw [abs_of_neg hp,abs_of_neg (hab.trans_lt hb)];exact neg_le_neg ht.1)
  exact hs.reg hp.ne (hs.left hp.le)
end Chambers.Fence.Fact.Shape
