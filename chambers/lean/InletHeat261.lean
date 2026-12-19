import InletFence261
import InletDock261

/-! Compactness of a nonexpanding return over the strong
    part of either side of the inner sheet. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
variable {a:Sheet}
open FourCycles.Confinement (delta_eq)
theorem Down.bound {S:Set Space} (h:Down (a.F t) x) (hw:t^2≤4*a.Δ)
    (hf:∀K,(field (a.F t)).PeriodicOrbit K → FourCycles.Surrounds K 0 → Lift.up '' K⊆S):Limit.AffineLocal.Stays (a.F t) S (peg x):=by
  obtain ⟨u,hd⟩:=h
  have hz:=(field_eval _ _).trans (a.mark t).1
  have hu:FourCycles.Confinement.HasRay (field (a.F t)) 0 x:=u.1
  rw [delta_eq hu hz,sub_nonpos] at hd
  obtain ⟨G,hG,hr⟩:=hu.orbit hz (sub_eq_zero.mp u.2)
  have he:peg x∈G:=launch0 x ▸ (hG.symm.subset (mem_singleton _)).1
  have hh:=hf _ hr.periodic (a.peg_polar hw hr.periodic he).1
  obtain ⟨z,T,hz,hK⟩:=Lift.of_periodic hr.periodic
  obtain ⟨r,ht⟩:=hK.symm.subset (mem_image_of_mem Lift.up he)
  refine ⟨_,_,hz.shift r,by simpa using ht,fun s=>hh (hK.subset (mem_range_self (s+r))),?_⟩
  have heq:range (affine ∘ fun s=>z (s+r))=G:=by
    rw [←Wheel.lift_eq hK]
    ext p
    constructor
    · rintro ⟨s,rfl⟩;exact mem_range_self (s+r)
    rintro ⟨s,rfl⟩;exact ⟨s-r,by simp⟩
  rw [←Chambers.Return.multiplier (hz.shift r) (heq.symm ▸ hr)]
  exact hd

end Hit
namespace Sheet
variable {a:Sheet} {u:Steps}
def out (z:Steps):Coeff:=z.1.F z.2
def Hot (z:Steps):=z.1.Valid ∧ z.1.Inner ∧ 0<z.2 ∧ z.1.Rising z.2
def Warm (z:Steps):=z.2^2<4*z.1.Δ ∧ ∃x,Hit.Down (out z) x
theorem cout:Continuous out:=by unfold out F;apply continuous_pi;intro i;fin_cases i <;>simp <;>fun_prop
theorem Warm.span (h:Warm u) (k:Hot u):u.2∈Ioo 0 u.1.cap:=by
  refine ⟨k.2.2.1,?_⟩
  have hh:=h.1
  rw [←k.1.radius] at hh
  nlinarith only [k.1.size,k.2.2.1,hh]
theorem Warm.seen (h:Warm u) (k:Hot u):u.2∈k.1.route.seen:=(Hit.seen k.1 (h.span k)).mpr h.2
theorem warm (h:a.Valid) (ht:t∈h.route.seen):Warm (a,t):=by
  have he:t∈Ioo 0 a.cap:=by obtain ⟨x,G,hx⟩:=ht;exact hx.ht
  exact ⟨h.narrow he,(Hit.seen h he).mp ht⟩
theorem Hot.closed (h:Hot u) (hc:u∈closure {z|Hot z ∧ Warm z}):Warm u:=by
  obtain ⟨a,t⟩:=u
  change a.Valid ∧ a.Inner ∧ 0<t ∧ a.Rising t at h
  obtain ⟨v,k,ht,hh⟩:=h
  obtain ⟨i,h,hj⟩:=hh.passive v k
  obtain ⟨S,hS,hi,hc'⟩:=h.shield k v
  have he:Limit.Inlet.Expands (a.F t) S:=v.expands (fun p he hd hm=>hj p he hd (fun he=>hi (he ▸ hm)))
  obtain ⟨l,hl,hm⟩:=closure_filter hc
  have hf:Tendsto out l (𝓝 (a.F t)):=(cout.tendsto _).mono_left hl
  have hw:t^2≤4*a.Δ:=(isClosed_le (show Continuous (fun v:Steps=>v.2^2) by fun_prop)
    (show Continuous (fun v:Steps=>4*v.1.Δ) by fun_prop)).mem_of_tendsto (tendsto_id.mono_left hl)
      (hm.mono fun _ h=>h.2.1.le)
  have hp:∀ᶠ z in (l:Filter Steps),∃r,0<r ∧ Limit.AffineLocal.Stays (out z) S (peg r):=by
    filter_upwards [hm,hc'.filter_mono hl] with z hz he
    obtain ⟨x,hx⟩:=hz.2.2
    exact ⟨x,hx.1.radius,Hit.Down.bound hx hz.2.1.le (he hz.1.2.1)⟩
  obtain ⟨r,hp⟩:=hp.choice
  have hs:=v.simple t
  have hi:=(v.range t).sector.infty.1
  obtain ⟨m,hm,hG⟩:=Limit.AffineLocal.held hS hf (Limit.Inlet.localized hs hi)
    (Limit.Inlet.localized (Wheel.simple_rev hs) (fun he=>hi (by simpa only [neg_one_smul,neg_neg] using scale_badInfinity (-1:ℝ) he))) hi he (hp.mono fun _ h=>h.2)
  have hr:Tendsto r l (𝓝 m.1):=hm.fst_nhds
  have he:peg m.1=m:=Prod.ext rfl (tendsto_nhds_unique tendsto_const_nhds hm.snd_nhds)
  rcases hG with ⟨heq,htr⟩|⟨G,hG,hi⟩
  · have hz:m.1=0:=by rw [←he] at heq;simpa [Sheet.F,vel,hom,peg] using congrArg Prod.snd heq
    have hu:m=0:=by rw [←he,hz];rfl
    rw [hu,(a.mark _).2.1] at htr
    exact (ht.ne' htr).elim
  have hx:0≤m.1:=ge_of_tendsto hr (hp.mono fun _ ht=>ht.1.le)
  have hx':0<m.1:=by
    rcases hx.eq_or_lt with hx|hx
    swap;exact hx
    obtain ⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩:=hG
    obtain ⟨u,hu⟩:=hi
    have hv:=(show FourCycles.Loop _ from ⟨z,hz,hn,T,hT,hper⟩).regular u
    exfalso;apply hv
    change (field (a.F t)).eval (z u)=0
    rw [hu,←he,←hx,field_eval];exact (a.mark _).1
  have hv:=(a.peg_polar hw hG (he.symm ▸ hi)).2
  exact ⟨hv,(Hit.periodic hw hx' hG (he.symm ▸ hi)).1.get_down hw (Hit.strong ht hv)⟩
end Sheet
end Chambers.Sct.Inlet
