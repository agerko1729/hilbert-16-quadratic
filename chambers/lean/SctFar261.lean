import SctRange261

/-! In the upper positive-rotation half-plane a surrounding
    orbit forces another equilibrium strictly above its mark. -/
open Set
noncomputable section
namespace Chambers.Sct
open FourCycles (Params DoubleParams Loop)
open FourCycles.Perko.Chart
variable {m : Plane} {c : RChart} {x y : ℝ}

def far (c : RChart) (y t : ℝ) :=
  c.q*c.g^2*t^4 - c.d*c.g*t^3*y+(c.j-c.B*c.g)*t^2*y^2+c.e*t*y^3+c.C*y^4

theorem far_eq (hy : y≠0) (ht : x≠0) : far c y x=x^2*y^2*c.R (y/x) := by
  unfold far R
  simp only [FourCycles.Perko.Chart.field,FourCycles.Poly.eval]
  field_simp;ring

theorem top_zero (hc : 0<c.C) (hy : 0<y) (hr : c.R y<0) :
    ∃ s, y≤s ∧ c.R s=0 := by
  have ha : 0<far c y 0 := by simpa [far] using mul_pos hc (pow_pos hy 4)
  have hb : far c y 1<0 := by
    rw [far_eq hy.ne' one_ne_zero,div_one]
    exact mul_neg_of_pos_of_neg (by positivity) hr
  have hv : Continuous (far c y) := by unfold far;fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hv.continuousOn ⟨hb.le,ha.le⟩
  have ht' : 0<t := ht.1.lt_of_ne fun h => ha.ne' (h.symm ▸ he)
  rw [far_eq hy.ne' ht'.ne'] at he
  exact ⟨y/t,(le_div_iff₀ ht').mpr (mul_le_of_le_one_right hy.le ht.2),
    (mul_eq_zero.mp he).resolve_left (by positivity)⟩

theorem further (hc : 0<c.C) (he : c.field.eval m=0) (hy : 0<m.2) (ho : c.HasOrbit m) :
    ∃ n, m.2<n.2 ∧ c.field.eval n=0 := by
  obtain ⟨_,⟨z,hz,hn,⟨T,hT,ht⟩,rfl⟩,hs⟩ := ho
  let L : Loop c.field := ⟨z,hz,hn,T,hT,ht⟩
  change FourCycles.Surrounds (range L.z) m at hs
  obtain ⟨r,hr⟩ := (frame.surrounds_level hs).2
  simp only [height] at hr
  have hp : ∀ t, 0<(L.z t).2 := by
    rcases half_plane L with hp|hp
    · exact hp
    exact ((hp r).not_gt (hy.trans hr)).elim
  obtain ⟨w⟩ := frame.nonempty_span L c.hor_T
  have hw : m.2 < (L.z w.b).2 := by
    have hh := w.hi r
    simp only [height] at hh
    exact hr.trans_le hh
  have hh := (restoring_signs L hp w m hs he).2 _ ⟨hw,le_rfl⟩
  obtain ⟨y,hy',hz⟩ := top_zero hc (hp _) hh
  exact ⟨(-c.g/y,y),hw.trans_le hy',by rw [c.field_nullcline ((hp _).trans_le hy').ne',hz];rfl⟩

theorem trace_eq (he : c.field.eval m=0) (hy : 0<m.2) :
    c.field.trace m=c.d+c.B*m.2-(1+2*c.q)*c.g/m.2 := by
  have hz := congrArg Prod.snd he
  simp [FourCycles.Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval] at hz
  have hx : m.1= -c.g/m.2 := (eq_div_iff hy.ne').mpr (by linarith only [hz])
  dsimp only [FourCycles.Perko.Chart.field,FourCycles.Field.trace,FourCycles.Poly.dx,FourCycles.Poly.dy]
  rw [hx];ring

def alone (F : FourCycles.Field) (m : Plane) :=
  ∀ n, F.eval n=0 → 0<n.2 → 0≤F.trace n → n=m

theorem Range.negative (h : Range c) (he : c.field.eval m=0) (hy : 0<m.2)
    (ht : 0≤c.field.trace m) (hs : alone c.field m) (ho : c.HasOrbit m) : c.B<0 := by
  by_contra! hb
  obtain ⟨n,hn,hz⟩ := further h.top he hy ho
  have hn' := hy.trans hn
  have hv := mul_pos (show 0<1+2*c.q by linarith only [h.pos]) h.base
  have h₁ := mul_le_mul_of_nonneg_left hn.le hb
  have h₂ := div_le_div_of_nonneg_left hv.le hy hn.le
  have hh : c.field.trace m≤c.field.trace n := by rw [trace_eq he hy,trace_eq hz hn'];linarith only [h₁,h₂]
  exact hn.ne' (congrArg Prod.snd (hs n hz hn' (ht.trans hh)))

end Chambers.Sct
