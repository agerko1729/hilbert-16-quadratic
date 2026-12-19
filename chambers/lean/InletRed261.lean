import InletSignal261

/-! A return pushing outwards on its exterior side,
    including a neutral return with this sign, is closed at
    a strong marked source. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Route
variable {L:Route} {u z:ℝ}
theorem not_return (a:L.Crossing s y K) (b:L.Crossing t x H) (c:L.Crossing u z G)
    (hs:s<t) (hu:t<u) (hx:x<y) (hz:y<z):False:=by
  obtain ⟨w,hw,hw'⟩:=exists_between hs
  have hh:L.Ok w:=⟨_,_,_,_,_,_,a,b,hw,hw',hx⟩
  obtain ⟨_,_,_,_,he,hR⟩:=a.bands b hw hw' hx
  obtain ⟨_,_,hU,hW,hE,hF⟩:=c.inside hh.valid (hw'.trans hu)
  exact larger he hh.double hU hE hF (peg_lt hW a.positive hz) (fun h=>inner_ne h hR.1) (L.up _ hh.valid _ a.positive)
end Route
namespace Hit
open Chambers.Sct.Inlet.Sheet
variable {a:Sheet}
def Red (f:Coeff) (x:ℝ):=Root f x ∧ ∀ᶠ y in 𝓝[>] x,0<D (f,y)
theorem Red.nonneg (h:Red (a.F t) x) (v:a.Valid) (ht:t∈v.route.interval)
    (hy:x<y) (hk:Transfer ((a,t),y)):0≤D (a.F t,y):=by
  by_contra! hn
  obtain ⟨u,hu,G,hG⟩:=(hk v).2 hn
  obtain ⟨K,hK⟩:=h.1.cross v ht
  have he:∀ᶠ z in 𝓝[>] x,Transfer ((a,t),z):=
    (((continuous_const.prodMk continuous_id).tendsto x).eventually (h.1.signal v ht)).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hz,hR,hU⟩:=((show ∀ᶠ z in 𝓝[>] x,z∈Ioo x y from Ioo_mem_nhdsGT hy).and (h.2.and he)).exists
  obtain ⟨s,hs,H,hH⟩:=(hU v).1 hR
  exact Route.not_return hH hK hG hs hu hz.1 hz.2
variable {ι:Type*} {l:Filter ι} [NeBot l] {u:ι→Steps} {r:ι→ℝ}
theorem Root.red (h:Root (a.F t) x) (v:a.Valid) (ht:t∈v.route.interval)
    (hu:Tendsto u l (𝓝 (a,t))) (hr:Tendsto r l (𝓝 x))
    (hk:∀ᶠ z in l,∃v:(u z).1.Valid,(u z).2∈v.route.interval ∧ Red (out (u z)) (r z)):Red (a.F t) x:=by
  have hc:Continuous (fun z:Steps×ℝ=>(out z.1,z.2)):=cout.comp continuous_fst |>.prodMk continuous_snd
  have hh:∀ᶠ z in 𝓝 ((a,t),x),Transfer z ∧ Ready (out z.1,z.2):=
    (h.signal v ht).and ((hc.tendsto _).eventually (regular h.1 (a.mark _).1).2)
  obtain ⟨A,hA,B,hB,hq⟩:=mem_nhds_prod_iff.mp hh
  have hn:∀ᶠ y in 𝓝[>] x,D (a.F t,y)≠0:=(h.isolated v ht).filter_mono (nhdsWithin_mono _ (fun _ h=>ne_of_gt h))
  refine ⟨h,?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hB,hn] with y hy hp hn
  have hw:Ready (a.F t,y):=(hq (show ((a,t),y)∈A ×ˢ B from ⟨mem_of_mem_nhds hA,hp⟩)).2
  have hd:Tendsto (fun z=>D (out (u z),y)) l (𝓝 (D (a.F t,y))):=
    (regular hw (a.mark _).1).1.continuousAt.tendsto.comp (((cout.tendsto _).comp hu).prodMk_nhds tendsto_const_nhds)
  apply lt_of_le_of_ne _ hn.symm
  apply ge_of_tendsto hd
  filter_upwards [hu.eventually hA,hr.eventually_lt_const hy,hk] with z hz he hg
  obtain ⟨k,hh,hm⟩:=hg
  exact Red.nonneg hm k hh he (hq (show (u z,y)∈A ×ˢ B from ⟨hz,hp⟩)).1
theorem Red.up (h:Red f x):0≤deriv (FourCycles.Confinement.delta (field f) 0) x:=by
  by_contra! hn
  let g:=FourCycles.Confinement.delta (field f) 0
  have hm:0<deriv (-g) x:=by rw [(differentiableAt_of_deriv_ne_zero (f:=g) hn.ne).hasDerivAt.neg.deriv];exact neg_pos.mpr hn
  have he:g x=0:=h.1.2
  obtain ⟨y,hy,hk⟩:=((rising_sign hm (by simp [he])).1.and h.2).exists
  exact (neg_pos.mp hy).not_ge hk.le
end Hit
end Chambers.Sct.Inlet
