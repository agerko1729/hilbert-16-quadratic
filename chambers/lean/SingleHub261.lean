import SingleDip261
import SingleSlack261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Hub
variable {g j x y a : ℝ}

theorem Fill.reaches (h : Fill g j x y a) (hs : Hub.safe g j x y a) :
    ∃X Y b,Fill g j X Y b ∧ Y<1 ∧ JoinedIn Twin.Pair.mixed (make g j x y a).boat (make g j X Y b).boat := by
  by_cases hy : y<1
  · exact ⟨x,y,a,h,hy,JoinedIn.refl (h.stream hs).inside⟩
  have ht := h.node_iff.mp (hs.resolve_left hy)
  rcases lt_or_ge (1-j) x with hx|hx
  · have hk : max x (2-x-j)<1 := max_lt h.mid (by linarith only [hx])
    obtain ⟨Y,hY,hY'⟩ := exists_between hk
    have hb := (le_max_left _ _).trans_lt hY
    have hc := (le_max_right _ _).trans_lt hY
    have hd := hY'.le.trans (le_of_not_gt hy)
    have he : 0<x+Y+j-2 := by linarith only [hc]
    exact ⟨x,Y,_,h.move le_rfl hb h.mid hd he,hY',h.low ht hb hd he⟩
  obtain ⟨X,d,hX,hX',hd,ht',hp⟩ := h.around hx
  have hf (u) (hu : u∈Icc x X) : Fill g j u (cut j u d) (a*y/cut j u d) :=
    h.move hu.1 (hp u hu).1 (hu.2.trans_lt hX') (hp u hu).2.1.le (by unfold cut;linarith only [hd])
  have hk : x∈Icc x X := ⟨le_rfl,hX.le⟩
  refine ⟨X,cut j X d,_,hf X ⟨hX.le,le_rfl⟩,ht',
    (h.low ht (hp x hk).1 (hp x hk).2.1.le (hf x hk).span).trans ?_⟩
  let w := Binest.Simul.mix x X
  let l := fun t => cut j (w t) d
  have hv (t) (ht : t∈unitInterval) : w t∈Icc x X := by
    unfold w Binest.Simul.mix
    constructor
    · linarith only [mul_nonneg ht.1 (sub_nonneg.mpr hX.le)]
    linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hX.le)]
  have hb (t) (ht : t∈unitInterval) : 0<l t := (h.l.trans_le (hv t ht).1).trans (hp _ (hv t ht)).1
  have hw : Continuous w := Binest.Simul.blending _ _
  have hl : Continuous l := by unfold l cut;fun_prop
  have hu := cross (g:=g) (fun _ => j) w l (fun t => a*y/l t) (fun t ht =>
    ⟨continuousAt_const,hw.continuousAt,hl.continuousAt,continuousAt_const.div hl.continuousAt (hb t ht).ne'⟩)
    (fun t ht => by
      have H : Fill g j (w t) (l t) (a*y/l t) := hf _ (hv t ht)
      refine ⟨H,.inr (H.node_iff.mpr ?_)⟩
      rw [H.rest (d:=d) rfl,div_mul_cancel₀ _ (hb t ht).ne']
      exact (hp _ (hv t ht)).2.2.le)
  simpa only [l,w,Binest.Simul.start,Binest.Simul.finish] using hu

theorem connected {v w : Well} (hv : v.Stream) (hw : w.Stream)
    (ha : v.A<0) (hb : w.A<0) (he : v.g=w.g) : JoinedIn Twin.Pair.mixed v.boat w.boat := by
  obtain ⟨j,x,y,h,hj⟩ := unpack hv.toInlet ha
  obtain ⟨J,X,Y,k,hk⟩ := unpack hw.toInlet hb
  rw [←he] at k hk
  obtain ⟨x,y,a,h,h₁,hp⟩ := h.reaches (h.safe (by rw [hj];exact hv))
  obtain ⟨X,Y,b,k,h₂,hq⟩ := k.reaches (k.safe (by rw [hk];exact hw))
  rw [hj] at hp
  rw [hk] at hq
  exact hp.trans ((h.together k h₁ h₂).trans hq.symm)
end Chambers.Flank.Hub