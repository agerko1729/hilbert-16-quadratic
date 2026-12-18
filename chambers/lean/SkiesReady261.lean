import SkiesHub261
import BinestTransfer261
import RootsOrder261

/-! Extraction of the extreme-root chart from a labeled
three-direction field, up to time reversal. -/
open Set Function
noncomputable section
namespace Chambers.Skies
open Chambers.Affine Wheel Chart
variable {f g : Coeff} {M : Matrix2} {u p q r : Plane}

theorem ordered (h : Form f) (ha : f 6 ≠ 0) (hc : (marks f).ncard = 3) :
    ∃ p ∈ marks f, ∃ q ∈ marks f, ∃ r ∈ marks f, p.1 < q.1 ∧ q.1 < r.1 := by
  obtain ⟨p,q,r,h₁,h₂,h₃,he⟩ := ncard_eq_three.mp hc
  have hp : p ∈ marks f := by simp [he]
  have hq : q ∈ marks f := by simp [he]
  have hr : r ∈ marks f := by simp [he]
  have hn {p q : Plane} (hp : p ∈ marks f) (hq : q ∈ marks f) (hn : p ≠ q) : p.1 ≠ q.1 :=
    (Tilt.Secant.make h ha hq hp hn).nx
  rcases lt_or_gt_of_ne (hn hp hq h₁) with u|u
  · rcases lt_or_gt_of_ne (hn hq hr h₃) with v|v
    · exact ⟨p,hp,q,hq,r,hr,u,v⟩
    rcases lt_or_gt_of_ne (hn hp hr h₂) with w|w
    · exact ⟨p,hp,r,hr,q,hq,w,v⟩
    exact ⟨r,hr,p,hp,q,hq,w,u⟩
  rcases lt_or_gt_of_ne (hn hp hr h₂) with v|v
  · exact ⟨q,hq,p,hp,r,hr,u,v⟩
  rcases lt_or_gt_of_ne (hn hq hr h₃) with w|w
  · exact ⟨q,hq,r,hr,p,hp,w,v⟩
  exact ⟨r,hr,q,hq,p,hp,w,u⟩


def antipode : Matrix2 := ((-1,0),(0,-1))
def turnedField (f : Coeff) : Coeff := ![f 0,-f 1,-f 2,f 3,f 4,f 5,f 6,-f 7,-f 8,f 9,f 10,f 11]
theorem anti (v : Plane) : act antipode v+0= -v := by ext <;> simp [act,antipode]
theorem turn (f : Coeff) : Pushes antipode 0 (-f) (turnedField f) := by
  refine ⟨by simp [antipode,determinant,wedge],?_⟩
  intro z
  ext <;> simp [turnedField,antipode,pairH,ext_apply,act,hom] <;> ring
theorem neg_push (h : Pushes M u f g) : Pushes M u (-f) (-g) := by
  refine ⟨h.nonsingular, fun z => ?_⟩
  have hx (k : Coeff) (w : Space) : pairH (-k) w= -pairH k w := by
    rw [←neg_one_smul ℝ k,pairH,smul_hom,neg_one_smul];rfl
  rw [hx,hx,act_neg,h.action]

theorem mark_rev (hp : p∈marks f) : -p∈marks (turnedField f) := by
  rw [←anti,mark_push (turn f)]
  exact ⟨by change vel (-f) p=0;rw [Node.neg_vel,show vel f p=0 from hp.1,neg_zero],by rw [Node.neg_det];exact hp.2⟩

def Ready (f : Coeff) := ∃(w : Trine.Data) (M : Matrix2) (u : Plane),w.Roots ∧ Pushes M u w.f f

theorem Ready.push (h : Ready f) (hf : Pushes M u f g) : Ready g := by
  obtain ⟨w,A,b,hw,he⟩ := h
  exact ⟨w,_,_,hw,he.comp hf⟩

theorem Three.ready (h : Three f p q r) (ha : Rect f) : Ready f := by
  obtain ⟨b,hb,_,_,_,_,hf⟩ := FourRoots.extract ⟨ha,.inr ⟨h.k,h.high⟩⟩ h.angle h.k
    h.first h.second h.third h.order h.neg h.pos
  let w := Trine.Data.castRow b (f 4)
  have hw : w.Roots := Trine.Data.cast_roots _ _ hb
  have hm := hw.scale hb.angle
  have he : w.F b.a=f := (Trine.Data.cast_field b (f 4) hb.angle).trans hf
  rw [he] at hm
  exact ⟨w,_,_,hw,hm⟩

theorem ready_rect (hf : Form f) (ha : f 6≠0) (hk : 1<f 3) (hr : (marks f).ncard=3) :
    Ready f ∨ Ready (-f) := by
  have hc : f 5<0 := by rcases hf.2 with h|h;exact (hk.not_gt h.2.1).elim;exact h.2
  obtain ⟨p,hp,q,hq,r,hs,hu,hv⟩ := ordered hf ha hr
  obtain ⟨hx,hz⟩ := FourRoots.spread hf ha hp hq hs hu hv
  have hn : q.1≠0 := by
    have he := hf.1.xy hq.1
    intro hh
    rw [hh,zero_mul] at he
    exact ha (by linarith only [he])
  rcases lt_or_gt_of_ne hn with hy|hy
  · exact .inl ((show Three f p q r from ⟨hk,hc,ha,hp,hq,hs,hu,hy,hz⟩).ready hf.1)
  have ht : Rect (turnedField f) := by simpa [Rect,turnedField] using hf.1
  have hh : Three (turnedField f) (-r) (-q) (-p) :=
    ⟨hk,hc,ha,mark_rev hs,mark_rev hq,mark_rev hp,neg_lt_neg hv,neg_neg_of_pos hy,neg_pos.mpr hx⟩
  exact .inr ((hh.ready ht).push (turn f).inverse)

theorem ready_twins (hf : f∈U) (ht : Binest.Twins f) (hg : angularTag f=3)
    (hl : leadingTag f=2) (hm : (marks f).ncard=3) : Ready f ∨ Ready (-f) := by
  have he : leadingTag f≠ -2 := by omega
  obtain ⟨A,b,_,ha,hj⟩ := Chart.normalize hf hg he
  have hc := form hf hg he
  have hh : leadingTag (transform f)=2 := by
    have hu := (Zeros.profile_index hf).2
    have hv := (Zeros.profile_index hj.target_mem).2
    have hp := Duet.joined_profile hj
    simp only [profile,Zeros.counts,Prod.mk.injEq] at hp
    omega
  have hk : 1<transform f 3 := by rcases hc.tags with h|h;omega;exact h.1
  have hn : (marks (transform f)).ncard=3 := by
    rw [mark_count hf] at hm
    rw [mark_count hj.target_mem]
    have hp := Duet.joined_profile hj
    simp only [profile,Zeros.counts,Prod.mk.injEq] at hp
    omega
  have hv := right_ne_zero_of_mul (Binest.N_pos (ht.push ha) hj.target_mem hc.1).ne'
  rcases ready_rect hc hv hk hn with h|h
  · exact .inl (h.push ha.inverse)
  exact .inr (h.push (neg_push ha.inverse))

end Chambers.Skies