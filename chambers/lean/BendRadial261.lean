import BendFrame261

/-! The radial deformation leaves the angular cubic unchanged.
    Here the active saddle and the point testing the split both
    lie on the line where the perturbation vanishes. -/
open Set
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine Wheel
open Offset (Raw)
variable (v : Well) (t z s : ℝ)

def gain := 1+v.g*s
def high := 1-v.g*s*(v.a-1)
def low := 1+v.g*s*(z+1)
def speed := v.high s*v.low z s/v.gain s
def twist := s*v.a*z/v.gain s
def tuck : Tuck where
  r := v.gain s
  η := v.g*s
  n := v.twist z s
  m := s*(v.a-z-v.a*z)+2*v.twist z s*v.g*s
  D := v.speed z s
  X := ⟨-v.p+v.g*s,t+s*v.a*z,-v.p*v.a*v.b*v.c,v.T+s*(v.a-z+1),
    v.data.E+s*v.a*z*v.g,v.data.J+v.g*t+s*(v.a-z)*v.g,v.g⟩

structure Room : Prop where
  gain : 0<v.gain s
  high : 0<v.high s
  low : 0<v.low z s
  index : v.g*s<v.p

variable {v t z s}
theorem NearEdge.room (k : v.NearEdge t z) (h : v.Base) (hs : s∈Icc 0 (v.window t z)) :
    v.Room z s := by
  have hz := h.left.trans k.1
  have hu := h.weight hz
  have hn := (le_div_iff₀ hu).mp hs.2
  have h₁ := sub_pos.mpr h.right
  have h₂ := add_pos zero_lt_one hz
  rcases (unit_iff _).mp h.unit with he|he
  · obtain ⟨hr,hp⟩ := k.2.2.1 he
    have hv : s*(v.a-1)<1 := by
      apply lt_of_mul_lt_mul_right _ h₂.le
      simpa [weight,mul_assoc] using hn.trans_lt hr
    have hw := lt_of_mul_lt_mul_right (hn.trans_lt hp) hu.le
    refine ⟨?_,?_,?_,?_⟩ <;> simp [gain,high,low,he] <;>
      nlinarith only [hs.1,hv,hw,mul_nonneg hs.1 hz.le]
  have hr := k.2.2.2 he
  have hv : s*(1+z)<1 := by
    apply lt_of_mul_lt_mul_left _ h₁.le
    simpa [weight,mul_assoc,mul_left_comm] using hn.trans_lt hr
  refine ⟨?_,?_,?_,?_⟩ <;> simp [gain,high,low,he] <;>
    nlinarith only [hs.1,hv,h.pos,mul_nonneg hs.1 hz.le,mul_nonneg hs.1 h₁.le]

theorem Room.speed (h : v.Room z s) : 0<v.speed z s := div_pos (mul_pos h.high h.low) h.gain

theorem Base.perturb (h : v.Base) (hs : v.Room z s) (p : Plane) :
    vel (v.tuck t z s).bend p=vel (v.F t) p+(s*v.beam z p) • (p-v.M) := by
  have hn := hs.gain.ne'
  rw [F,v.terms h.unit]
  rcases (unit_iff _).mp h.unit with hg|hg <;>
    ext <;>simp [vel,hom,Raw.make,Tuck.bend,tuck,beam,M,pole,speed,twist,hg] <;>
    field_simp <;> (try simp [gain,high,low,hg]) <;>ring

theorem Base.rate_bend (h : v.Base) (hs : v.Room z s) (p : Plane) :
    tr (v.tuck t z s).bend p=tr (v.F t) p+s*(3*v.beam z p-v.weight z) := by
  have hn := hs.gain.ne'
  rw [F,v.terms h.unit]
  simp [tr,Raw.make,Tuck.bend,tuck,beam,twist,Well.weight]
  field_simp
  unfold gain;ring

theorem Base.mark_beam (h : v.Base) : v.beam z v.M=v.weight z := by
  rcases (unit_iff _).mp h.unit with he|he <;>simp [beam,M,pole,Well.weight,he] <;>ring

theorem Base.not_beam (h : v.Base) (hz : 0<z) :
    v.beam z (v.pole v.a)=0 ∧ v.beam z (v.pole (-z))=0 := by
  have he := (zero_lt_one.trans h.right).ne'
  rcases (unit_iff _).mp h.unit with hg|hg <;>
    constructor <;>simp [beam,pole,hg] <;>field_simp <;>ring

end Chambers.Flank.Well