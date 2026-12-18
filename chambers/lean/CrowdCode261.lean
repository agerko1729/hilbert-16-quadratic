import CrowdNode261
import CrowdPack261
import CrowdStretch261

/-! Reduction of the two-mark coverage to the weak
section on which the lower station is alone. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {m n z : Plane} {p : Raw} {w : Binest.Data} {t : ℝ}

def unit (p : Raw) : Raw := ⟨p.q,p.B*p.g,p.C*p.g^2,p.d,p.e*p.g,p.j,1⟩
def short (p : Raw) (m : Plane) : Plane := (m.1,m.2/p.g)

theorem unit_frame (h : Oval p) :
    ∃M : Matrix2,0<determinant M ∧ Pushes M 0 p.make (unit p).make ∧ ∀z,act M z+0=short p z := by
  let M : Matrix2 := ((1,0),(0,p.g⁻¹))
  have hm : 0<determinant M := by simpa [M,determinant,wedge] using inv_pos.mpr h.offset
  have hz (z : Plane) : act M z+0=short p z := by ext <;> simp [M,act,short,div_eq_mul_inv,mul_comm]
  refine ⟨M,hm,?_,hz⟩
  apply Binest.push_vel hm.ne'
  intro u;rw [hz]
  ext <;> simp [M,act,short,vel,hom,Raw.make,unit] <;> field_simp [h.offset.ne'] <;> ring

theorem unit_oval (h : Oval p) : Oval (unit p) := by
  refine ⟨h.lo,h.hi,?_,zero_lt_one⟩
  unfold unit;dsimp only
  linarith only [mul_neg_of_neg_of_pos h.gap (sq_pos_of_pos h.offset)]

theorem Both.unit (h : Both p m n) :
    Both (Crowd.unit p) (short p m) (short p n) ∧
      tr (Crowd.unit p).make (short p m)=tr p.make m ∧
      JoinedIn Dual.Tied.wall (p.make,m,n) ((Crowd.unit p).make,short p m,short p n) := by
  obtain ⟨M,hM,k,he⟩ := unit_frame h.toOval
  have hm := h.top.push k
  have hn := h.bot.push k
  have ht := (k.eigenvalues m).1
  have hw : TraceWall.Wall p.make m n 1 (-1) := h.point
  have hj := hw.path k hM
  simp only [he] at hm hn ht hj
  exact ⟨⟨unit_oval h.toOval,h.full.push k,Wheel.simple_push k h.simple,hm,hn,
    div_pos h.hiY h.offset,div_neg_of_neg_of_pos h.loY h.offset⟩,ht,hj⟩

theorem Roots.top_eq (h : Roots w) (hg : Oval (w.chart t)) (ha : Tests.At (w.F t) m) (hy : 0<m.2) : m=w.a := by
  rcases h.all ha.zero with rfl|rfl|rfl|rfl
  · rfl
  · exact ((h.signs t).2.2.1.not_ge ha.det.le).elim
  · exact (h.sides.2.1.not_ge hy.le).elim
  exact ((h.node hg).2.not_ge (focal ha).le).elim

theorem upper_pack (h : Oval p) (hs : SimpleZeros p.make) (hg : p.g=1)
    (hm : vel p.make m=0) (hy : 0<m.2) (hn : vel p.make n=0) (hw : n.2<0)
    (hz : vel p.make z=0) (he : z≠m) (hx : z.1<0) :
    ∃u, Roots u ∧ u.chart p.B=p := by
  have hrect := rectangular p
  have hm' : m.1<0 := neg_of_mul_neg_left ((hrect.xy hm).trans_lt (neg_neg_of_pos h.offset)) hy.le
  have hn' : 0<n.1 := pos_of_mul_neg_left ((hrect.xy hn).trans_lt (neg_neg_of_pos h.offset)) hw.le
  have hz' : z.1≠m.1 := by
    intro e
    apply he
    rw [(hrect.point hz h.offset.ne').2,e,←(hrect.point hm h.offset.ne').2]
  obtain ⟨w,ha,hx,hb,hy,hp⟩ := pack h hg hm hn hz hm' hn' hx hz'
  have hl : w.q=p.q := congrArg Raw.q hp
  obtain ⟨u,hu,he⟩ := sorted (hl.symm ▸ h.lo) (hl.symm ▸ h.hi) ha hx hb hy
    (show SimpleZeros (w.F p.B) by rwa [Binest.Data.F,hp])
  exact ⟨u,hu,he.trans hp⟩

def Hook := ∀w : Binest.Data,Roots w → Both (w.chart w.right) w.a w.b →
    w.left<w.right → Access (w.F w.right,w.a,w.b)

theorem coded (finish : Hook) (h : Roots w) (hv : Both (w.chart t) m n)
    (ht : tr (w.F t) m=0 ∨ tr (w.F t) n=0) : Access (w.F t,m,n) := by
  have hm := h.top_eq hv.toOval hv.top hv.hiY
  have hn := h.lower hv.bot.zero hv.loY.le
  subst m;subst n
  have ha : 0≤tr (w.F t) w.a := hv.trace.1
  have hb : tr (w.F t) w.b≤0 := hv.trace.2
  rw [w.rateL h.A.ne',le_div_iff₀ h.A,zero_mul,sub_nonneg] at ha
  rw [w.rateR h.B.ne',div_le_iff₀ h.B,zero_mul,sub_nonpos] at hb
  rcases ha.eq_or_lt with he|he
  · subst t;exact h.easy hv.toOval hb
  rw [w.rateL h.A.ne',w.rateR h.B.ne'] at ht
  have hr := ht.resolve_left (div_pos (sub_pos.mpr he) h.A).ne'
  have ht' := sub_eq_zero.mp ((div_eq_zero_iff.mp hr).resolve_right h.B.ne')
  subst t;exact finish w h hv he

theorem packet (finish : Hook) (h : Both p m n) (hg : p.g=1)
    (ht : tr p.make m=0 ∨ tr p.make n=0) (hz : vel p.make z=0) (he : z≠m) (hx : z.1<0) :
    Access (p.make,m,n) := by
  obtain ⟨u,hu,hp⟩ := upper_pack h.toOval h.simple hg h.top.zero h.hiY h.bot.zero h.loY hz he hx
  let t := p.B
  change u.chart t=p at hp
  rw [←hp] at h ht ⊢
  exact coded finish hu h ht

theorem entry (finish : Hook) (h : Both p m n) (ht : tr p.make m=0) : Access (p.make,m,n) := by
  obtain ⟨k,he,hj⟩ := h.unit
  apply Access.trans _ hj
  have hz := k.full (short p m) (short p n)
  push Not at hz
  obtain ⟨z,hz,hu,hv⟩ := hz
  rcases lt_or_gt_of_ne ((rectangular _).point hz k.offset.ne').1 with hx|hx
  · exact packet finish k rfl (.inl (he.trans ht)) hz hu hx
  apply Access.unflip
  exact packet finish k.opp rfl (.inr (by simp [he,ht])) (z:= -z) (by rwa [opp_vel])
    (neg_injective.ne hv) (neg_neg_of_pos hx)
end Chambers.Fence.Crowd
