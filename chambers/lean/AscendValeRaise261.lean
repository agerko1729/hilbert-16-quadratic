import AscendValeRoute261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Bautin.Sky.Press (Gains V stroke bill inward)
variable {a : Patch → Plane} {F : Patch × ℝ → Patch} {d : Base} {J I c : ℝ}
variable {b : Bool} {f : Coeff}

variable {v i : ℝ}
def raise (i : ℝ) : Base := (0,1,i)
theorem raise_gain (p : Params) (hi : 0 < i) : Gains p (raise i) := by
  simpa [Gains,stroke,bill,raise]

theorem gust_gain (h : Mark p) (hi : 0 < i) (hg : 0<Shelf.grade p) : Gains p (wind p i) := by
  have ha := h.range.1
  have hp : 0<press p i := by unfold press;positivity
  have he : stroke p (wind p i)= -1 := by
    change -(V p).1/(V p).1= -1
    rw [neg_div,div_self (Bautin.Sky.Press.stem h.toArea).ne]
  have hb : bill p (wind p i)=0 := by simp [bill,FourCycles.Variation.κ,h.flat]
  unfold Gains
  rw [he,hb]
  have ht : (wind p i).2.2= -(V p).2.2+press p i*i := by
    simp only [wind,Shelf.rate,press];field_simp;ring
  rw [ht]
  exact ⟨by change -1*p.direction.e+0< -p.direction.e+press p i;linarith,by linarith [mul_pos hp hi]⟩

theorem raise_speed (p : Params) (i v : ℝ) : speed p v (raise i)=v^2*(i-v) := by
  unfold speed raise;ring
theorem Crash.choose_raise (h : Crash p v) (b : Bool) :
    ∃ i∈Ioo (0:ℝ) 1,signed b (speed p v (raise i)) := by
  cases b
  · obtain ⟨i,hi,hi'⟩ := exists_between h.low
    exact ⟨i,⟨hi,hi'.trans h.high⟩,by rw [raise_speed];exact mul_neg_of_pos_of_neg (sq_pos_of_pos h.low) (sub_neg.mpr hi')⟩
  obtain ⟨i,hi,hi'⟩ := exists_between h.high
  exact ⟨i,⟨h.low.trans hi,hi'⟩,by rw [raise_speed];exact mul_pos (sq_pos_of_pos h.low) (sub_pos.mpr hi)⟩

theorem Gate.raises (h : Gate f b p) : ∃ i∈Ioo (0:ℝ) 1,Seat p b (raise i) := by
  by_cases hs : SimpleZeros (model p)
  · exact ⟨1/2,by norm_num,.inl (h.station hs)⟩
  obtain ⟨v,hc⟩ := h.toMark.toArea.crash h.toMark.zero h.toMark.range.1 h.toMark.positive hs
  obtain ⟨i,hi,hv⟩ := Crash.choose_raise hc b
  exact ⟨i,hi,.inr ⟨v,hc,hv⟩⟩

theorem Seat.raised (h : Seat p b (raise i)) (hp : Mark p) (hi : 0 < i) (hg : 0<Shelf.grade p) :
    Seat p b (wind p i) := by
  rcases h with h|⟨v,h,hv⟩
  · exact .inl h
  right
  have he := powers hp hi.le hg
  refine ⟨v,h,?_⟩
  rw [gust hp h hi.le,show v^2*press p i*(i-v)=press p i*(v^2*(i-v)) by ring]
  rw [raise_speed] at hv
  cases b
  · exact mul_neg_of_pos_of_neg he hv
  exact mul_pos he hv

theorem straight_reg (d : Base) (z : Patch × ℝ) : AnalyticAt ℝ (straight d) z := by
  apply ContDiffAt.analyticAt
  unfold straight;fun_prop

theorem Seat.straight (hs : Seat p b d) (h : Area p) :
    ∀ᶠ z in 𝓝 (code p,(0:ℝ)),0<z.2 → side (form z.1) b → side (form (Vale.straight d z)) b := by
  have hF := straight_reg d (code p,0)
  rcases hs with hs|⟨v,hc,hd⟩
  · have ht := side_cont h.toIndex hs
    rw [←straight_start d (code p)] at ht
    filter_upwards [hF.continuousAt.eventually ht] with z hz _ _ using hz
  have hh : HasDerivAt (fun t=>well (form (Vale.straight d (code p,t))) v) (speed p v d) 0 :=
    well_D p v (Duets.OneEach.L_rate _ _ _) (Duets.OneEach.L₀ ..)
  have hw := forward_side h hc hF (straight_start _ _) hh hd
  filter_upwards [hw] with z hz ht ha
  apply hz ht (.inr ?_)
  simpa using ha

end Chambers.Ascend.Basin.Vale
