import RimHyperbola261

/-! The two branches of one wing of the shifted hyperbola
chart, with consistent velocity signs on the marked ordinate. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Hyperbola
open FourCycles (Params)
open Chambers.Affine
variable {p : Params} {f : Coeff} {K : Set Plane} {d e t : ℝ}

structure Scan (p : Params) (f : Coeff) (K : Set Plane) (d : ℝ) where
  unit : d^2=1
  flow : Shifted f p
  guard : Guard f K
  finite : (zeros f).Finite
  b : ℝ
  ridge : (vertical d unit).Ridge guard b

theorem Shifted.scan (s : Shifted f p) (h : Guard f K) (hz : (zeros f).Finite) (hd : d^2=1) :
    Nonempty (Scan p f K d) := by
  obtain ⟨b,hb⟩ := (s.has_face hd).ridge h
  exact ⟨⟨hd,s,h,hz,b,hb⟩⟩

namespace Scan
variable (s : Scan p f K d)

def B := vertical d s.unit
include s in
theorem nz : d≠0 := by intro h;simpa [h] using s.unit
def r := s.B.radius s.guard s.b
theorem pos : 0<s.r := s.B.pos s.guard s.b
def point (he : e≠0) := s.ridge.take (mul_ne_zero he s.nz)
def path (he : e≠0) (t : ℝ) := s.point he t + center p
def Y (_ : Scan p f K d) (t : ℝ) := p.A+d*t
def move (he : e≠0) (t : ℝ) := e*speed p (s.path he t)

theorem cont (he : e≠0) : ContinuousOn (s.path he) (Icc 0 s.r) :=
  (s.ridge.cont _).add continuousOn_const

theorem mem (he : e≠0) (ht : t∈Icc 0 s.r) :
    s.point he t ∈ s.B.part K s.b (e*d) ∧ s.B.X (s.point he t)=t :=
  s.ridge.spec _ ht

theorem ordinate (he : e≠0) (ht : t∈Icc 0 s.r) : (s.path he t).2=s.Y t := by
  have hv := (s.mem he ht).2
  rw [B,(axes s.unit _).1] at hv
  change (s.point he t).2+p.A=p.A+d*t
  linear_combination d*hv - (s.point he t).2*s.unit

theorem above (ht : t∈Icc 0 s.r) : 0<s.Y t := by
  have ha := ((s.flow.has_face s.unit).elevation s.guard).away s.b
  change 0<p.A+d*s.r at ha
  rcases le_total 0 d with h|h
  · exact add_pos_of_pos_of_nonneg s.flow.range.1 (mul_nonneg h ht.1)
  unfold Y;linarith [mul_le_mul_of_nonpos_left ht.2 h]

theorem move_cont (he : e≠0) : ContinuousOn (s.move he) (Icc 0 s.r) := by
  intro x hx
  exact continuousWithinAt_const.mul ((speed_cont p (by rw [s.ordinate he hx];exact s.above hx)).comp_continuousWithinAt
    (s.cont he x hx))

theorem normal (he : e≠0) (t : ℝ) : s.B.X (vel f (s.point he t))=d*(p.field.eval (s.path he t)).2 := by
  rw [B,(axes s.unit _).1,s.flow.speed];rfl

theorem stop (he : e≠0) : s.move he s.r=0 := by
  have ht := s.normal he s.r
  have heq : s.point he s.r = s.B.boundary s.guard s.b := s.ridge.top _
  rw [heq,show s.B.X (vel f (s.B.boundary s.guard s.b))=0 from s.ridge.apex (s.flow.has_face s.unit)] at ht
  simp [move,speed,(mul_eq_zero.mp ht.symm).resolve_left s.nz]

theorem strict (he : e≠0) (ht : t∈Ico 0 s.r) (hn : vel f (s.point he t)≠0) : 0<s.move he t := by
  have hm := s.mem he (Ico_subset_Icc_self ht)
  have hd := s.ridge.normal (s.flow.has_face s.unit) (mul_ne_zero he s.nz) hm.1 (hm.2.trans_lt ht.2) hn
  change 0 < (e*d)*s.B.X (vel f (s.point he t)) at hd
  rw [s.normal,show (e*d)*(d*(p.field.eval (s.path he t)).2)=e*(p.field.eval (s.path he t)).2 by
    linear_combination e*(p.field.eval (s.path he t)).2*s.unit] at hd
  have hy : 0 < (s.path he t).2 := (s.ordinate he (Ico_subset_Icc_self ht)).symm ▸ s.above (Ico_subset_Icc_self ht)
  have hp := FourCycles.Saddle.S_pos p hy
  unfold move speed
  rw [←mul_div_assoc,mul_left_comm]
  exact div_pos (mul_pos hp hd) (sq_pos_of_pos hy)

theorem sign (he : e≠0) (ht : t∈Icc 0 s.r) : 0≤s.move he t := by
  rcases eq_or_lt_of_le ht.2 with rfl|hr
  · rw [s.stop]
  by_cases hz : vel f (s.point he t)=0
  · have hh : p.field.eval (s.path he t)=0 := (s.flow.speed _).symm.trans hz
    simp [move,speed,hh]
  exact (s.strict he ⟨ht.1,hr⟩ hz).le

theorem seam (he : e≠0) : (s.point he 0).2=0 ∧ 0<e*(s.point he 0).1 := by
  obtain ⟨hm,hx⟩ := s.mem he (left_mem_Icc.mpr s.pos.le)
  have hh := Face.seam s.guard (mul_ne_zero he s.nz) hm hx
  rw [B,(axes s.unit _).1] at hx
  rw [B,(axes s.unit _).2] at hh
  refine ⟨(mul_eq_zero.mp hx).resolve_left s.nz,?_⟩
  linarith only [hh,congrArg (· * (e*(s.point he 0).1)) s.unit]

theorem start (he : e≠0) : 0<s.move he 0 := by
  refine s.strict he ⟨le_rfl,s.pos⟩ ?_
  intro hn
  have hh := s.flow.y (s.point he 0)
  obtain ⟨hz,hp⟩ := s.seam he
  simp [hn,hz,s.flow.range.1.ne',right_ne_zero_of_mul hp.ne'] at hh

theorem join {v : ℝ} (u : Scan p f K v) (he : e≠0) : s.move he 0=u.move he 0 := by
  obtain ⟨ha,hx⟩ := s.seam he
  obtain ⟨hb,hy⟩ := u.seam he
  have hm := mul_pos hx hy
  rw [mul_mul_mul_comm,←pow_two] at hm
  have hp := pos_of_mul_pos_right hm (sq_nonneg e)
  have ht : s.point he 0=u.point he 0 := by
    let B := vertical 1 (by norm_num)
    apply Face.same_ray (B:=B) (s.mem he (left_mem_Icc.mpr s.pos.le)).1.1
      (u.mem he (left_mem_Icc.mpr u.pos.le)).1.1
    · simp [B,(axes (d:=1) (by norm_num) _).1,ha]
    · simp [B,(axes (d:=1) (by norm_num) _).1,hb]
    simpa [B,(axes (d:=1) (by norm_num) _).2] using hp
  rw [move,move,path,path,ht]

end Scan
end Chambers.Wheel.Hyperbola
