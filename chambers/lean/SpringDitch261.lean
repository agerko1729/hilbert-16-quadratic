import SpringTide261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Basin.Vale.Scalar (air air_pos channel channel_D stream_up)
open Tests (chart)
open FourCycles.Perko.Chart (scaled scaled_velocity periodic_energy y_velocity)
variable {L:Loop (chart p).field}
open Perko.Chart (frame restoring_signs)
structure Ditch (p:Raw) (M N u y:ℝ):Prop where
  range:inside M N y
  test:(y<u ∧ tide p u≤tide p y ∧ ∀z∈Ico y u,0<well p z) ∨
       (u<y ∧ tide p y≤tide p u ∧ ∀z∈Ioc u y,well p z<0)
theorem lies (hh:∀t,inside M N (L.z t).2) (hm:Surrounds (range L.z) m) (he:(chart p).field.eval m=0):
    ∃ y,Ditch p M N m.2 y:=by
  obtain ⟨s⟩:=frame.nonempty_span L (chart p).hor_T
  have hs:=restoring_signs L (fun t=>(hh t).1) s m hm he
  simp only [well_eq] at hs
  obtain ⟨E,hE,h⟩:=adjusted (fun t=>(hh t).1) (tide p m.2)
  by_contra! hn
  have go (t:ℝ) (ht:(L.z t).2≠m.2):0<deriv E t:=by
    rw [(h t).deriv]
    have ha:0<air (-p.q) (L.z t).2:=air_pos ..
    rcases ht.lt_or_gt with hu|hu
    · have ho:(L.z s.a).2≤(L.z t).2:=by simpa only [Perko.Chart.height] using s.lo t
      have hr:=hs.1 _ ⟨ho,hu⟩
      have hc:tide p (L.z t).2<tide p m.2:=lt_of_not_ge fun hv=>
        hn _ ⟨hh t,.inl ⟨hu,hv,fun v hv=>hs.1 _ ⟨ho.trans hv.1,hv.2⟩⟩⟩
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hr) (sub_neg.mpr hc)
    have ho:(L.z t).2≤(L.z s.b).2:=by simpa only [Perko.Chart.height] using s.hi t
    have hr:=hs.2 _ ⟨hu,ho⟩
    have hc:tide p m.2<tide p (L.z t).2:=lt_of_not_ge fun hv=>
      hn _ ⟨hh t,.inr ⟨hu,hv,fun v hv=>hs.2 _ ⟨hv.1,hv.2.trans ho⟩⟩⟩
    exact mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos ha) hr) (sub_pos.mpr hc)
  have ht:Monotone E:=by
    apply monotone_of_deriv_nonneg (fun t=>(h t).differentiableAt)
    intro t
    by_cases he:(L.z t).2=m.2
    · rw [(h t).deriv,he,sub_self,mul_zero]
    exact (go t he).le
  obtain ⟨t,hc⟩:=(frame.surrounds_level hm).1
  rw [Perko.Chart.height,Perko.Chart.height] at hc
  have hk:IsLocalMin E t:=by
    apply Eventually.of_forall
    intro y
    obtain ⟨u,hu,he⟩:=hE.exists_mem_Ioc L.pos y t
    rw [he];exact ht hu.1.le
  exact (go t hc.ne).ne' hk.deriv_eq_zero
theorem Family.ditch (h:Family p M N) (hd:Double p m):∃ y,Ditch p M N m.2 y:=by
  obtain ⟨_,G,hg⟩:=hd.red
  have ha:=h.safe (hd.view.room h) hd.1.pos hd.2 G hg.orbit
  have hm:=(hd.view.room h).surround hg.orbit
  have ho:=hg.orbit
  have he:=hd.view.2.2.1
  rw [Tests.spec] at ho he
  obtain ⟨z,hz,hz',⟨T,hT,hper⟩,rfl⟩:=ho
  exact lies (L:=⟨z,hz,hz',T,hT,hper⟩) (fun t=>ha _ (mem_range_self t)) hm he
end Chambers.Rock.Spring