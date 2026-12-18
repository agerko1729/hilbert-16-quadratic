import BinestData261

/-! Realization of the reciprocal-root parameters whenever
both marks are occupied. -/
open Set
noncomputable section
namespace Chambers.Binest
open Chambers.Affine Wheel Chart
variable {f : Coeff} {p q : Plane}

theorem det_pos (h : occupied f p) : 0 < det f p :=
  by linarith only [(occupied_focus h).2,sq_nonneg (tr f p)]

theorem pack {f : Coeff} {A B : ℝ} (h : Rect f) (hg : f 6 = 1)
    (ht : 0 < f 3*f 5) (ha : 0 < A) (hb : 0 < B) (hp : quartic f (-A) = 0)
    (hq : quartic f B = 0) :
    ∃ w : Data, w.A = A ∧ w.B = B ∧ 0 < w.X ∧ 0 < w.Y ∧ w.F (f 4) = f := by
  let c := Chart.Pair.pack f A B
  have h₁ : c.F = f := by
    rw [show c.F = Chart.Pair.wrap f from
      Chart.Pair.unpack (left_ne_zero_of_mul ht.ne') ha.ne' hb.ne' (add_pos ha hb).ne' hp hq]
    rw [←make_raw h];simp [Chart.Pair.wrap,raw,Offset.Raw.make,hg,rect]
  have he : c.k*c.C > 0 := by rw [←c.id3,←c.id5,h₁];exact ht
  have hz : 0 < c.k^2*c.A*c.B := mul_pos (mul_pos (sq_pos_of_ne_zero (left_ne_zero_of_mul he.ne')) ha) hb
  have hc : c.H < 0 := by
    apply neg_of_mul_neg_right _ hz.le
    unfold Chart.Pair.Data.C at he;linarith only [he]
  have hh : 0 < -c.h := by unfold Chart.Pair.Data.H at hc;linarith only [hc,sq_nonneg c.W]
  let l := Real.sqrt (-c.h)
  have hl := Real.sq_sqrt hh.le
  have hr := Real.sqrt_nonneg (-c.h)
  have hu : 0 < l-c.W ∧ 0 < l+c.W := by
    unfold Chart.Pair.Data.H at hc
    unfold l
    constructor <;> nlinarith only [hc,hr,hl]
  let w : Data := ⟨c.k,c.A,l-c.W,c.B,l+c.W⟩
  refine ⟨w,rfl,rfl,hu.1,hu.2,?_⟩
  have h₂ : (l-c.W)*(l+c.W) = -c.H := by unfold l Chart.Pair.Data.H;linarith only [hl]
  rw [←h₁,show c.F 4 = c.m from rfl,Data.form,Chart.Pair.Data.F]
  have hD : w.D = c.Q := by unfold w Data.D Chart.Pair.Data.Q;dsimp only;ring
  have hC : w.C = c.C := by
    unfold w Data.C Chart.Pair.Data.C; dsimp only
    linear_combination c.k*c.A*c.B*h₂
  have hE : w.E = c.E := by
    unfold w Data.E Chart.Pair.Data.E;dsimp only
    linear_combination c.k*(c.A-c.B)*h₂
  have hJ : w.J+c.m = c.P := by
    unfold w Data.J Chart.Pair.Data.P;dsimp only
    linear_combination -c.k*h₂
  rw [hC,hD,hE,hJ]

theorem extract (h : Twins f) (hf : f ∈ U) (hr : Rect f) (hs : Shape f) (hg : f 6 = 1) :
    ∃ w t, Data.Valid w t ∧ f = w.F t ∧ occupied (w.F t) w.a ∧ occupied (w.F t) w.b := by
  obtain ⟨p,q,hp,hq,hy,hz⟩ := output h hr
  have h₁ := (occupied_focus hp).1
  have h₂ := (occupied_focus hq).1
  have hu := hr.xy h₁
  have hv := hr.xy h₂
  rw [hg] at hu hv
  have ha : 0 < -p.1 := neg_pos.mpr (neg_of_mul_neg_left (by linarith only [hu]) hy.le)
  have hb : 0 < q.1 := pos_of_mul_neg_left (by linarith only [hv]) hz.le
  have ht : 0 < f 3*f 5 := by
    rcases hs with ⟨ha,hg⟩|⟨ha,_,hb⟩
    · apply mul_pos_of_neg_of_neg ha
      apply neg_of_mul_neg_right (a:=4*(1-f 3)) _ (by linarith only [ha])
      unfold gap at hg;linarith only [hg,sq_nonneg (f 4)]
    exact mul_pos ha hb
  obtain ⟨hpx,hpy⟩ := hr.point h₁ (by rw [hg];norm_num)
  obtain ⟨hqx,hqy⟩ := hr.point h₂ (by rw [hg];norm_num)
  obtain ⟨w,hA,hB,hX,hY,hw⟩ := pack hr hg ht ha hb
    (by rw [neg_neg]; exact (hr.root hpx).mp (hpy ▸ h₁)) ((hr.root hqx).mp (hqy ▸ h₂))
  let t := f 4
  change w.F t = f at hw
  have hw₁ : w.a = p := by rw [Data.a,hA,neg_neg,←hg,←hpy]
  have hw₂ : w.b = q := by rw [Data.b,hB,←hg,←hqy]
  rw [←hA] at ha;rw [←hB] at hb
  have hL : occupied (w.F t) w.a := by rw [hw,hw₁];exact hp
  have hR : occupied (w.F t) w.b := by rw [hw,hw₂];exact hq
  have hm := det_pos hL
  have hn := det_pos hR
  rw [w.detL ha.ne',div_pos_iff_of_pos_right ha] at hm
  rw [w.detR hb.ne',div_pos_iff_of_pos_right hb] at hn
  have hU := pos_of_mul_pos_left (pos_of_mul_pos_left hm (add_pos ha hY).le) (add_pos ha hb).le
  have hV := pos_of_mul_pos_left (pos_of_mul_pos_left hn (add_pos hb hX).le) (add_pos hb ha).le
  have hN := N_pos h hf hr
  rw [←hw] at hN hs
  change 0 < t*w.P*1 at hN
  refine ⟨w,t,⟨⟨ha,hb,hX,hY,hU,hV⟩,?_,by linarith only [hN]⟩,hw.symm,hL,hR⟩
  rcases hs with hs|hs
  · exact .inl hs
  exact .inr ⟨hs.1,hs.2.1⟩

end Chambers.Binest
