import SingleCup261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Hub
open Binest.Simul
variable {g j x y a J X Y b t : ℝ}
def safe (g j x y a : ℝ) := y<1 ∨ 4*(make g j x y a).indexN≤(make g j x y a).traceSeed (-(make g j x y a).b)^2
theorem cross (j x y a : ℝ → ℝ)
    (hc : ∀t∈unitInterval,ContinuousAt j t ∧ ContinuousAt x t ∧ ContinuousAt y t ∧ ContinuousAt a t)
    (hs : ∀t∈unitInterval,Fill g (j t) (x t) (y t) (a t) ∧ safe g (j t) (x t) (y t) (a t)) :
    JoinedIn Twin.Pair.mixed (make g (j 0) (x 0) (y 0) (a 0)).boat (make g (j 1) (x 1) (y 1) (a 1)).boat := by
  apply Well.afloat (V:=fun s => make g (j s) (x s) (y s) (a s))
  · intro t ht
    obtain ⟨hj,hx,hy,ha⟩ := hc t ht
    have hw := (hs t ht).1
    have hz : ContinuousAt (fun t => z (j t) (x t) (y t) (a t)) t := by
      unfold z;fun_prop (disch := exact hw.span.ne')
    exact ⟨continuousAt_const.div hj hw.pos.ne',ha,hx.mul hz,hy.mul hz,continuousAt_const⟩
  exact fun t ht => (hs t ht).1.stream (hs t ht).2

theorem Cup.merge (h : Cup g j x y) (k : Cup g J X Y) (ht : t∈unitInterval) :
    Cup g (Binest.Simul.mix j J t) (Binest.Simul.mix x X t) (Binest.Simul.mix y Y t) := by
  refine ⟨h.unit,Binest.Simul.above h.pos k.pos ht,?_,Binest.Simul.above h.l k.l ht,?_,Binest.Simul.below h.mid k.mid ht,?_⟩
  · have hh := Binest.Simul.below h.polar k.polar ht
    unfold Binest.Simul.mix at *;linarith only [hh]
  · have hh := Binest.Simul.above (sub_pos.mpr h.r) (sub_pos.mpr k.r) ht
    unfold Binest.Simul.mix at *;linarith only [hh]
  have hh := Binest.Simul.above h.span k.span ht
  unfold Binest.Simul.mix at *;linarith only [hh]

theorem Fill.together (h : Fill g j x y a) (k : Fill g J X Y b) (hu : y<1) (hv : Y<1) :
    JoinedIn Twin.Pair.mixed (make g j x y a).boat (make g J X Y b).boat := by
  let f := fun t => floorH (Binest.Simul.mix j J t) (Binest.Simul.mix x X t) (Binest.Simul.mix y Y t)+Binest.Simul.mix (a-floorH j x y) (b-floorH J X Y) t
  have hc (t) (ht : t∈unitInterval) : ContinuousAt f t := by
    have he := h.toCup.merge k.toCup ht
    have hp := (mul_pos (by norm_num : (0:ℝ)<4) (add_pos zero_lt_one he.pos)).ne'
    have hq := (mul_pos he.l (he.l.trans he.r)).ne'
    have hj := (Binest.Simul.blending j J).continuousAt (x:=t)
    have hx := (Binest.Simul.blending x X).continuousAt (x:=t)
    have hy := (Binest.Simul.blending y Y).continuousAt (x:=t)
    apply ContinuousAt.add _ (Binest.Simul.blending _ _).continuousAt
    unfold floorH fee
    fun_prop (disch := assumption)
  have hh := cross (g:=g) (Binest.Simul.mix j J) (Binest.Simul.mix x X) (Binest.Simul.mix y Y) f
    (fun t ht => ⟨(Binest.Simul.blending _ _).continuousAt,(Binest.Simul.blending _ _).continuousAt,(Binest.Simul.blending _ _).continuousAt,hc t ht⟩)
    (fun t ht => ⟨⟨h.toCup.merge k.toCup ht,lt_add_of_pos_right _ (Binest.Simul.above (sub_pos.mpr h.tall) (sub_pos.mpr k.tall) ht)⟩,
      .inl (Binest.Simul.below hu hv ht)⟩)
  simpa [f,Binest.Simul.start,Binest.Simul.finish] using hh
end Chambers.Flank.Hub