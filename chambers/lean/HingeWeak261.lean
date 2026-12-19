import HingeSteer261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k l h:ℝ}
variable {T R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
def Weak (f:Coeff):=Land f ∧ tr f 0=0 ∧ Inlet f
theorem Weak.active (h:Weak f):Active f:=h.1.move h.2.1.ge h.2.2
theorem descent (h:Land f) (ht:0<tr f 0) (hd:Down f 0) (he:Beam f a):∃g,Weak g ∧ Beam g a:=by
  have hv:=tube (s:=bottom f 0) (T:=0) (fun t ht' => lower h ht ht')
  have hg:ContinuousAt (fun d:ℝ=>(f,d)) 0:=by fun_prop
  obtain ⟨d,hd',hp⟩:=((hg.eventually hv).filter_mono nhdsWithin_le_nhds |>.and
    (show ∀ᶠd in 𝓝[>] (0:ℝ),0<d from self_mem_nhdsWithin)).exists
  let P:=leg f (-1) d
  let t:=bottom f d
  have hn:t<0:=last_neg h ht hp.le
  have h₀:P 0=f:=base ..
  have hc:Continuous P:=leg_cont continuous_const _ continuous_const continuous_id
  have hw (u) (hu:u∈Icc t 0):Land (P u):=hd' _ ⟨(higher h ht hp.le).trans hu.1,hu.2⟩ h.pin
  obtain ⟨x,hx,_⟩:=hd.hit h.axis.zero
  have hI (u) (hu:u∈Ico t 0):Inlet (P u):=by
    have hk:Wheel.Turns f (P u):=by
      rw [←h₀]
      exact turning f _ hp hu.2
    obtain ⟨hl,hr⟩:=forward (h.guide ht) (hw _ ⟨hu.1,hu.2.le⟩).axis h.hot.1 hk hx
    exact ⟨x,hx.1.pos,hr,hl⟩
  have hA (u) (hu:u∈Icc t 0):Active (P u):=by
    rcases hu.2.eq_or_lt with rfl|hr
    · rw [h₀];exact h.active ht.le hd
    exact (hw _ hu).move (lower_warm h hp.le hu.1) (hI u ⟨hu.1,hr⟩)
  have ht':t∈Icc t 0:=⟨le_rfl,hn.le⟩
  exact ⟨P t,⟨hw _ ht',bottom_eq h hp.le,hI _ ⟨le_rfl,hn⟩⟩,
    connect isPreconnected_Icc hc.continuousOn hA ⟨hn.le,le_rfl⟩ ht' (by rwa [h₀])⟩
def Reached (f:Coeff):=∃a,Beam f a ∧ Rock.Spring.Access a
theorem Reached.yields (h:Reached f) (hh:Beam f a):Rock.Spring.Access a:=by
  obtain ⟨_,hv,hs⟩:=h;exact hs.prepend (hh.join hv)
def WeakAll:Prop:=∀f,Weak f→Reached f
theorem Land.close (h:Land f) (ht:0<tr f 0) (hp:Pair f 0) (hf:f∈U) (hw:WeakAll):Rock.Spring.Access f:=by
  obtain ⟨g,hg,hk⟩:=descent h ht hp.down (h.beam ht hp (Cove.live hf))
  exact (hw _ hg).yields hk

end Chambers.Hinge
