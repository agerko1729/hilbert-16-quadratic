import InletWash261

/-! The exterior return retains a definite radius when
    the marked trace alone decreases to zero. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
variable {a:Sheet}
theorem Red.above (h:Red (a.F s) x) (v:a.Valid) (hs:s∈v.route.interval)
    (hy:v.route.Crossing t y H) (ht:s<t):y≤x:=by
  by_contra! hn
  obtain ⟨K,hK⟩:=h.1.cross v hs
  have he:∀ᶠ z in 𝓝[>] x,Transfer ((a,s),z):=
    (((continuous_const.prodMk continuous_id).tendsto x).eventually (h.1.signal v hs)).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hz,hR,hU⟩:=((show ∀ᶠ z in 𝓝[>] x,z∈Ioo x y from Ioo_mem_nhdsGT hn).and (h.2.and he)).exists
  obtain ⟨u,hu,G,hG⟩:=(hU v).1 hR
  exact Route.not_return hG hK hy hu ht hz.1 hz.2
end Hit
namespace Sheet
variable {a:Sheet}
theorem shearPush (a:Sheet) (t r:ℝ):Push (fun x:ℝ=>(a,t-x)) r:=by
  refine ⟨Hit.sh,?_,fun x hx=>⟨0,Hit.Root.shear hx⟩⟩
  change HasDerivAt (a.F ∘ fun x:ℝ=>t-x) Hit.sh r
  simpa using (Hit.dsh a (t-r)).scomp r ((hasDerivAt_id' r).const_sub t)
theorem Cold.slide (h:Cold (a,t)) (v:a.Valid) (k:a.Inner) (hs:0<s) (ht:s≤t)
    (he:∀r∈Icc s t,a.Falling r):Cold (a,s):=by
  let F:=fun r:ℝ=>(a,t-r)
  have hh:Cold (F 0):=by simpa [F] using h
  have hw:∀r∈Icc 0 (t-s),Cool (F r):=by
    intro r hr
    have hx:t-r∈Icc s t:=by constructor <;>linarith only [hr.1,hr.2]
    exact ⟨v,k,hs.trans_le hx.1,he _ hx⟩
  have hj:=hh.ride (by unfold F;fun_prop) (sub_nonneg.mpr ht) hw (fun x _ _=>shearPush a t x)
  simpa [F] using hj
theorem Cold.weak (h:Cold (a,t)) (v:a.Valid) (k:a.Inner) (ht:0<t)
    (he:∀s∈Icc 0 t,a.Falling s):False:=by
  obtain ⟨x,hx⟩:=h.2
  obtain ⟨K,hK⟩:=Hit.Root.cross hx.1 v (v.ins ht h.1)
  have hu:∀ᶠ s in 𝓝[>] (0:ℝ),(a,s)∈Frigid x:=by
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    obtain ⟨hw,y,hy⟩:=h.slide v k hs.1 hs.2.le (fun r hr=>he r ⟨hs.1.le.trans hr.1,hr.2⟩)
    exact ⟨⟨v,k,hs.1,he _ ⟨hs.1.le,hs.2.le⟩⟩,hw,y,Hit.Red.above hy v (v.ins hs.1 hw) hK hs.2,hy⟩
  have hx':(a,0)∈closure (Frigid x):=isClosed_closure.mem_of_tendsto
    (((continuous_const.prodMk continuous_id).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds)
    (hu.mono fun _ h=>subset_closure h)
  have hm:=he _ ⟨le_rfl,ht.le⟩
  obtain ⟨_,y,hy,hd,_⟩:=hm.arrives v k (fun _=>hx.1.radius) hx'
  exact (hm.wash v k hy).not_ge hd
theorem Cold.low (h:Cold (a,t)) (v:a.Valid) (k:a.Inner) (ht:0<t) (hs:a.σ t<0) (hg:a.atTrace a.u t<0):False:=by
  apply h.weak v k ht
  intro r hr;right;unfold σ atTrace at *;constructor <;>linarith only [hr.2,hs,hg]
theorem Cold.high (h:Cold (a,t)) (v:a.Valid) (k:a.Inner) (ht:0<t) (hs:0<a.σ 0) (hg:a.atTrace a.v t<0):False:=by
  apply h.weak v k ht
  intro r hr;left;unfold σ atTrace at *;constructor <;>linarith only [hr.1,hr.2,hs,hg]
end Sheet
end Chambers.Sct.Inlet
