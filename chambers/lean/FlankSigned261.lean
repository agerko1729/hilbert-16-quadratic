import FlankScale261
open Set
noncomputable section
namespace Chambers.Flank
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m n : Plane} {e : ℝ}
def flip (e : ℝ) (p : Raw) : Raw := ⟨p.q,e*p.B,p.C,e*p.d,p.e,p.j,e*p.g⟩
def turn (e : ℝ) (m : Plane) : Plane := (e*m.1,m.2)
theorem unit_iff (e : ℝ) : |e|=1 ↔ e=1 ∨ e= -1 := by
  constructor
  · intro h;rcases le_total 0 e with he|he
    · exact .inl (by rwa [abs_of_nonneg he] at h)
    exact .inr (by rw [abs_of_nonpos he] at h;linarith only [h])
  rintro (rfl|rfl) <;> norm_num
theorem cancel (h : |e|=1) (t : ℝ) : e*(e*t)=t := by rcases (unit_iff e).mp h with rfl|rfl <;> simp
theorem twice (h : |e|=1) (p : Raw) : flip e (flip e p)=p := by simp [flip,cancel h]
theorem redo (h : |e|=1) (m : Plane) : turn e (turn e m)=m := by simp [turn,cancel h]
theorem zero (h : |e|=1) (he : vel p.make m=0) : vel (flip e p).make (turn e m)=0 := by
  rcases (unit_iff e).mp h with rfl|rfl
  · simpa [flip,turn] using he
  have hv := (Tests.map_right p).forward m
  rw [Tests.mx_formula,Node.neg_vel,he,neg_zero,act_zero] at hv
  simpa [flip,turn,Tests.right,Tests.X] using hv
theorem sign_det (h : |e|=1) (p : Raw) (m : Plane) : det (flip e p).make (turn e m)=det p.make m := by
  rcases (unit_iff e).mp h with rfl|rfl
  · simp [flip,turn]
  simpa [flip,turn,Tests.right,Tests.X] using Tests.right_det p m
theorem sign_trace (h : |e|=1) (p : Raw) (m : Plane) : tr (flip e p).make (turn e m)=e*tr p.make m := by
  rcases (unit_iff e).mp h with rfl|rfl
  · simp [flip,turn]
  simpa [flip,turn,Tests.right,Tests.X] using Tests.right_trace p m
theorem rectify (p : Raw) : Chart.Rect p.make := by simp [Chart.Rect,Raw.make]
theorem identity (p : Raw) : Binest.raw p.make=p := by simp [Binest.raw,Raw.make]

theorem pack (h : Tests.Split p m n) (hh : |p.g|=1) (ht : m.2=1) :
    ∃w:Binest.Data,w.Roots ∧ w.A=1 ∧ flip p.g (w.chart (p.g*p.B))=p ∧
      turn p.g w.a=m ∧ turn p.g w.b=n := by
  let v := flip p.g p
  have he : v.make 6=1 := by change p.g*p.g=1;simpa using cancel hh 1
  have hj : p.C<0 := by
    have hx : 0<4*(1-p.q) := by linarith only [h.q]
    exact neg_of_mul_neg_right (by linarith only [h.gap,sq_nonneg p.B]) hx.le
  have ha : 0<det v.make (turn p.g m) := (sign_det hh _ _).symm ▸ h.dm
  have hb : 0<det v.make (turn p.g n) := (sign_det hh _ _).symm ▸ h.dn
  obtain ⟨w,hr,hw,hm,hn⟩ := Binest.pack_split (rectify v) he (mul_pos_of_neg_of_neg h.q hj)
    (zero hh h.top) (zero hh h.bot) h.high h.low ha hb
  have hv : w.chart (p.g*p.B)=v := by
    have h' := congrArg Binest.raw hw
    change Binest.raw (w.chart (p.g*p.B)).make = Binest.raw v.make at h'
    rwa [identity,identity] at h'
  have hu : w.a.2=1 := (congrArg Prod.snd hm).trans ht
  have hk : w.A=1 := by
    change (-1)/(-w.A)=1 at hu
    rw [div_eq_iff (neg_ne_zero.mpr hr.A.ne')] at hu
    linarith only [hu]
  exact ⟨w,hr,hk,(congrArg (flip p.g) hv).trans (twice hh _),
    (congrArg (turn p.g) hm).trans (redo hh _),(congrArg (turn p.g) hn).trans (redo hh _)⟩
end Chambers.Flank