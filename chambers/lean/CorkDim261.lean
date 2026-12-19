import CorkWind261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
open Basin
open Jump.Shoal (Two)
variable {a:Sheet} {r d:ℝ}
def approach (a:Sheet) (f:Coeff):=∃ᶠ g in 𝓝 a.ash,g∈Hopf.plus ∧ JoinedIn U f g
def gloom (f:Coeff):=∃a:Sheet,a.Side ∧ Bow.A a+a.v<0 ∧ ¬circuit a.ash ∧ approach a f ∧
    (a.sign≤0 ∨ ¬Bow.safe a)
theorem viaWeak (h:a.Side) (ht:0<tr (a.F 0) (loc a)) (hn:Twin.Pair.Absent (a.F 0) (loc a))
    (he:approach a f) (hc:¬circuit a.ash):Dusk f ∨ gloom f:=by
  rcases le_or_gt 0 (Bow.A a+a.v) with hv|hv
  · obtain ⟨hp,hs⟩:=Bow.mid h (water h ht) hv
    have hz:=dusk h hs hp hn
    have hh:=Hopf.approaches_of_frequent hz he
    exact .inl (weak h ht hv hn (Node.Elliptic.related_of hh)).dusk
  by_cases hk:0<a.sign ∧ Bow.safe a
  · have hh:Bow.aboard a:=⟨h,hv,hk⟩
    have hz:=dusk h hk.2 hk.1 hn
    have hm:Bow.reached f:=⟨a,hh,Node.Elliptic.related_of (Hopf.approaches_of_frequent hz he)⟩
    exact .inl hm.dusk
  exact .inr ⟨_,h,hv,hc,he,by simpa only [not_and_or,not_lt] using hk⟩
namespace Crew
variable (h:Crew a r)
include h
theorem weakP:pulse a r (endAt a r)=0:=by rw [pulse,h.stop];ring
theorem finish (hx:endAt a r<duration a) (hv:∀d∈Ico 0 (endAt a r),JoinedIn U f (port a r d)):
    Dusk f ∨ gloom f:=by
  let d:=endAt a r
  let w:=deck a d
  let b:=sail a r d
  have hp:w.Law a r d 0:=belong h.side ⟨h.hp.le,hx⟩
  have he:tr (seek a r d 0) 0=w.speed*0:=by rw [watched h.side hx,h.weakP]
  have h₀:arc a r d=b.ash:=by unfold arc;rw [h.weakP];rfl
  have h₁:=hp.occupancy he (h.away h.hp)
  have h₂:0<tr (b.F 0) (loc b):=by
    have ht:tr (seek a r d 0) (loc a)=w.speed*tr (b.F 0) (loc b):=by
      rw [←hp.spot,←add_zero (act _ _),((hp.fixed he).eigenvalues _).1,smul_tr]
      rfl
    exact pos_of_mul_pos_right (ht ▸ h.heat h.hp) hp.fast.le
  have hh:approach b f:=by
    unfold approach;rw [←h₀]
    apply ((inward (r:=r) h.side hx).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio d))).frequently
    apply Eventually.frequently
    filter_upwards [show ∀ᶠ x in 𝓝[<] d,x∈Ioo 0 d from Ioo_mem_nhdsLT h.hp] with x hu
    have hz:=hv _ (Ioo_subset_Ico_self hu)
    have hq:x∈Ico 0 (duration a):=⟨hu.1.le,hu.2.trans hx⟩
    exact ⟨inside_arc h hq hu.2,hz.trans (bridge h.side hq hz.target_mem)⟩
  have hc:¬circuit b.ash:=by
    rw [←h₀];intro hn
    exact h.clear ⟨h.hp,le_rfl⟩ ((launch h.side ⟨h.hp.le,hx⟩).orbital.carry_circuit (scale_circuit hp.fast hn))
  exact viaWeak hp.inside h₂ h₁ hh hc
theorem exit (hj:JoinedIn U f (port a r 0)) (hs:Two f) (ho:(field f).cycles.encard=1)
    (hn:Bridge.dual (seek a r 0 0)≠0) (ht:endAt a r≠duration a):Basin.sunny f ∨ gloom f ∨ snag f:=by
  by_cases hk:snag f
  · exact .inr (.inr hk)
  rcases lt_or_gt_of_ne ht with he|he
  · rcases h.finish he (fun _ hd=>h.run hj hs hk hn hd (hd.2.trans he).le) with hh|hh
    · exact .inl (.inl hh)
    exact .inr (.inl hh)
  exact .inl (h.sunny he (h.run hj hs hk hn ⟨(dur h.side).le,he⟩ le_rfl) hs ho)
end Crew
end Sheet.Bowing
end Chambers.Sct.Inlet
