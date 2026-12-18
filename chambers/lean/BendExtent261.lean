import SpokeAccess261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine Wheel
variable (v : Well) (t z : ℝ)

def goal := v.shiftTime t/2
def weight := (v.a-1)*(1+z)
def beam (u : Plane) := v.g*u.1+v.a-z+v.a*z*u.2
def light (u : Plane) := v.beam z (act (v.axes t) u+v.M)
def window := v.goal t/v.weight z

def NearEdge := v.b<z ∧ z<v.c ∧
    (v.g=1 → v.goal t<1+z ∧ v.goal t<v.p*v.weight z) ∧ (v.g= -1 → v.goal t<v.a-1)

variable {v t z}

theorem Base.weight (h : v.Base) (hz : 0<z) : 0<v.weight z :=
  mul_pos (sub_pos.mpr h.right) (add_pos zero_lt_one hz)

theorem Fork.extent (w : v.Fork t) (h : v.Base) (hw : v.p*(w.l-1)<1) :
    (v.g=1 → v.goal t<1+v.c ∧ v.goal t<v.p*v.weight v.c) ∧ (v.g= -1 → v.goal t<v.a-1) := by
  have hk := w.lo.trans w.lt
  have hn := w.hi
  have hl := w.lo
  constructor
  · intro hg
    have hp := h.pos
    have hs := w.sum
    rw [T,hg,mul_one] at hs
    have hu : v.A*(w.l+w.n)<2*v.p*v.c := by
      have hv := mul_pos hp (show 0<v.c-v.b+1+v.a by linarith only [h.lower,h.right])
      linarith only [hv,hs]
    have hb : v.A*(w.n-1)<2*v.p*(1+v.c) := by
      nlinarith only [hu,hp,mul_pos h.polar (show 0<w.l+1 by linarith only [hl])]
    have ha : v.A*(w.l-1)<2*v.p*(1+v.c) :=
      (mul_lt_mul_of_pos_left (sub_lt_sub_right w.lt 1) h.polar).trans hb
    constructor
    · rw [goal,w.duration]
      have hd := mul_lt_mul_of_pos_right hw (mul_pos h.polar (sub_pos.mpr hk))
      apply lt_of_mul_lt_mul_left _ hp.le
      nlinarith only [hd,hb]
    rw [goal,w.duration,Well.weight]
    have hd := mul_lt_mul_of_pos_right ha (sub_pos.mpr hk)
    have hh := mul_pos hp (add_pos zero_lt_one (h.left.trans h.lower))
    nlinarith only [hd,mul_lt_mul_of_pos_left hn hh]
  intro hg
  have hu : v.A*(w.l-1)<2 := by
    rw [A,hg];nlinarith only [hw,hl]
  rw [goal,w.duration]
  nlinarith only [mul_lt_mul_of_pos_right hu (sub_pos.mpr hk),hn]

theorem Fork.near (w : v.Fork t) (h : v.Base) (hw : v.p*(w.l-1)<1) :
    ∀ᶠ z in 𝓝[<] v.c,v.NearEdge t z := by
  obtain ⟨ha,hb⟩ := w.extent h hw
  have hc : ∀ᶠ z in 𝓝 v.c,v.g=1 → v.goal t<1+z ∧ v.goal t<v.p*v.weight z := by
    by_cases he : v.g=1
    · have h₁ : Continuous (fun z:ℝ => 1+z) := by fun_prop
      have h₂ : Continuous (fun z:ℝ => v.p*v.weight z) := by unfold Well.weight;fun_prop
      filter_upwards [h₁.continuousAt.eventually_const_lt (ha he).1,
        h₂.continuousAt.eventually_const_lt (ha he).2] with z hz hz' _ using ⟨hz,hz'⟩
    exact Eventually.of_forall (fun _ h => (he h).elim)
  filter_upwards [(eventually_gt_nhds h.lower).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    hc.filter_mono nhdsWithin_le_nhds] with z hz hz' hu using ⟨hz,hz',hu,hb⟩

end Chambers.Flank.Well