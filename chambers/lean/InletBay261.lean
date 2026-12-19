import InletSouth261

/-! Passing from a fiber to the entire weak lower-saddle region. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a b:Sheet}
def House (a:Sheet) (f:Coeff):=∃x,(a.place x).South ∧ Dock (a.place x,0) f
def Bay (f:Coeff):=∃a:Sheet,a.South ∧ Dock (a,0) f
theorem Inner.smooth (h:a.Inner) (hw:1<a.w):ContinuousAt sign a:=by
  have hu:1-a.u≠0:=(sub_pos.mpr h.2.1).ne'
  have hv:1-a.v≠0:=(sub_neg.mpr h.2.2).ne
  have hw:1-a.w≠0:=(sub_neg.mpr hw).ne
  unfold sign V;fun_prop
theorem Inside.found (h:a.Inside):∃f,a.House f:=by
  let b:=a.place a.bar
  have hb:b.Inside:=h
  have hx:=hb.basin rfl
  have ha:=((hb.data ⟨le_rfl,h.key.2⟩).1.smooth hb.hw).eventually_lt_const hx
  have hp:Continuous a.place:=by unfold Sheet.place;fun_prop
  obtain ⟨u,hu,hh⟩:=((show ∀ᶠ u in 𝓝[>] a.bar,u∈Ioo a.bar 1 from Ioo_mem_nhdsGT h.key.2).and
    (((hp.tendsto _).eventually ha).filter_mono nhdsWithin_le_nhds)).exists
  have hi:(a.place u).South:=⟨h,hu,hh⟩
  obtain ⟨f,hf⟩:=hi.supported.get
  exact ⟨f,u,hi,hf⟩
theorem South.fiber (h:a.South) (hx:x∈Ioc a.bar a.u):(a.place x).South:=by
  refine ⟨h.1,⟨hx.1,hx.2.trans_lt h.2.1.2⟩,?_⟩
  rcases hx.2.eq_or_lt with he|he
  · rw [he];exact h.2.2
  exact (h.1.down hx.1.le he h.2.1.2).trans h.2.2
theorem South.reaches (h:a.South) (hf:Dock (a,0) f) (hx:x∈Ioc a.bar a.u):Dock (a.place x,0) f:=by
  let F:=fun x:ℝ=>(a.place x,(0:ℝ))
  have hc:Continuous F:=by unfold F place;fun_prop
  apply hf.transfer (isPreconnected_Ioc.image F hc.continuousOn) _ ⟨a.u,⟨h.2.1.1,le_rfl⟩,rfl⟩ ⟨x,hx,rfl⟩
  rintro _ ⟨z,hz,rfl⟩;exact (h.fiber hz).supported
theorem House.unique (h:a.House f) (k:a.House g):JoinedIn U f g:=by
  obtain ⟨x,h,hx⟩:=h;obtain ⟨y,k,hy⟩:=k
  rcases le_total x y with he|he
  · exact hx.unique (k.reaches hy ⟨h.2.1.1,he⟩)
  exact (h.reaches hx ⟨k.2.1.1,he⟩).unique hy
theorem House.prepend (h:a.House f) (hh:JoinedIn U g f):a.House g:=⟨_,h.choose_spec.1,h.choose_spec.2.prepend hh⟩
theorem South.near (h:a.South):∀ᶠ b:Sheet in 𝓝 a,b.Inside → b.South:=by
  have hh:=h.1.hn.ne'
  have hj:=h.1.hR.ne'
  have hc:ContinuousAt bar a:=by unfold bar GT GA;fun_prop
  filter_upwards [hc.eventually_lt cu.continuousAt h.2.1.1,cu.continuousAt.eventually_lt_const h.2.1.2,
    (h.seat.2.1.smooth h.1.hw).eventually_lt_const h.2.2] with b hb hk he hi
  exact ⟨hi,⟨hb,hk⟩,he⟩
theorem House.near (h:a.House f):∀ᶠ b:Sheet in 𝓝 a,b.Inside → b.House f:=by
  obtain ⟨x,h,hg⟩:=h
  have hc:Continuous (fun b:Sheet=>b.place x):=by unfold place;fun_prop
  have hs:Continuous (fun b:Sheet=>(b.place x,(0:ℝ))):=hc.prodMk continuous_const
  filter_upwards [(hc.tendsto a).eventually h.near,(hs.tendsto a).eventually hg.near] with b hb hg hi
  exact ⟨x,hb hi,hg (hb hi).seat⟩
def tub:Set Space:=(Ioo 0 1 ×ˢ Ioo 0 1) ×ˢ Ioo 0 1
def loadTub (z:Space):Sheet:=((z.1.1,0),(1+z.1.2/z.1.1,1+(z.1.2+2*(1-z.1.2)*z.2)/z.1.1))
def readTub (a:Sheet):Space:=((a.q,a.q*(a.v-1)),a.q*(a.w-a.v)/(2*(1-a.q*(a.v-1))))
theorem Inside.fits (h:a.Inside):a.readTub∈tub ∧ loadTub a.readTub=a.place 0:=by
  have hh:=mul_pos h.hq (sub_pos.mpr h.2.2.1)
  have hg:0<1-a.q*(a.v-1):=by linarith only [h.2.2.2,hh]
  refine ⟨⟨⟨h.1,mul_pos h.hq (sub_pos.mpr h.2.1),sub_pos.mp hg⟩,div_pos hh (mul_pos two_pos hg),
    (div_lt_one (mul_pos two_pos hg)).mpr (by linarith only [h.2.2.2])⟩,?_⟩
  change ((a.q,0),(1+_/a.q,1+_/a.q))=((a.q,0),(a.v,a.w))
  dsimp [readTub];congr 2 <;>field_simp [h.hq.ne',hg.ne'] <;>ring
theorem loaded {z:Space} (h:z∈tub):(loadTub z).Inside:=by
  obtain ⟨⟨q,u⟩,v⟩:=z
  change (q∈Ioo 0 1 ∧ u∈Ioo 0 1) ∧ v∈Ioo 0 1 at h
  have hq:=h.1.1.1
  have hu:=sub_pos.mpr h.1.2.2
  refine ⟨h.1.1,lt_add_of_pos_right 1 (div_pos h.1.2.1 hq),?_,?_⟩
  · change 1+u/q<1+(u+2*(1-u)*v)/q
    gcongr;exact lt_add_of_pos_right _ (mul_pos (mul_pos two_pos hu) h.2.1)
  change q*(1+u/q+(1+(u+2*(1-u)*v)/q))<2*(1+q)
  field_simp
  linarith only [mul_pos hu (sub_pos.mpr h.2.2)]
theorem Bay.join (hf:Bay f) (hg:Bay g):JoinedIn U f g:=by
  let W:=loadTub '' tub
  have hc:ContinuousOn loadTub tub:=by
    intro z hz;have hn:z.1.1≠0:=hz.1.1.1.ne'
    apply ContinuousAt.continuousWithinAt
    unfold loadTub;fun_prop
  have hw:IsPreconnected W:=((isPreconnected_Ioo.prod isPreconnected_Ioo).prod isPreconnected_Ioo).image _ hc
  have hh (x:W):x.val.Inside:=by obtain ⟨z,hz,he⟩:=x.2;rw [←he];exact loaded hz
  let :PreconnectedSpace W:=Subtype.preconnectedSpace hw
  let r:=fun x:W=>x.val.House f
  have he:IsLocallyConstant r:=by
    apply (IsLocallyConstant.iff_eventually_eq r).mpr
    intro x
    obtain ⟨g,hg⟩:=(hh x).found
    filter_upwards [(continuous_subtype_val.tendsto x).eventually hg.near] with y hy
    have hv:=hy (hh y)
    exact propext ⟨fun h=>hg.prepend (h.unique hv),fun h=>hv.prepend (h.unique hg)⟩
  obtain ⟨a,h,hf⟩:=hf;obtain ⟨b,k,hg⟩:=hg
  let x:W:=⟨a.place 0,_,h.1.fits.1,h.1.fits.2⟩
  let y:W:=⟨b.place 0,_,k.1.fits.1,k.1.fits.2⟩
  have ht:r y:=(he.apply_eq_of_preconnectedSpace x y).mp ⟨a.u,h,hf⟩
  exact House.unique ht ⟨b.u,k,hg⟩
end Sheet
end Chambers.Sct.Inlet
