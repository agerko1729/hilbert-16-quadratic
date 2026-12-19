import MarinaPrior261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Marina
open Chambers.Affine
variable {f g:Coeff} {m:Plane} {q B C s t x:ℝ} {L:Matrix2}
def Fleet (q B C:ℝ):Set Matrix2:={A | Ship (poly q B C A)}
def mates (f:Coeff) (q B C:ℝ):Set Matrix2:={A | A∈Fleet q B C ∧ JoinedIn U f (poly q B C A)}
theorem Ship.near (h:Ship f):∀ᶠ g in 𝓝 f,vel g 0=0→Ship g:=by
  have ht:Continuous (fun g=>tr g 0):=by unfold tr;fun_prop
  have he:=((continuous_id.prodMk continuous_const:Continuous (fun g:Coeff=>(g,(0:Plane)))).tendsto f).eventually
    ((Capture.upper f h.reg).mark h.reg h.spin.base)
  filter_upwards [open_U.mem_nhds h.reg,ht.continuousAt.eventually_const_lt h.trace,h.spin.near,he] with g hu ht hr he hg
  exact ⟨hu,ht,hr hg,(congrArg Prod.snd (he hg)).trans h.count⟩
theorem fleet_open:IsOpen (Fleet q B C):=by
  apply isOpen_iff_mem_nhds.mpr
  intro A (h:Ship (poly q B C A))
  exact ((cont_poly.tendsto A).eventually h.near).mono fun _ hk=>hk zero
structure Run (q B C:ℝ) (L:Matrix2) (t:ℝ):Prop where
  pos:0<t
  before:∀ s∈Ico 0 t,drift q B C L s∈Fleet q B C
  edge:drift q B C L t∉Fleet q B C
theorem start (h:Ship (poly q B C L)):∃ t,Run q B C L t:=by
  let S:=Icc 0 Real.pi ∩ (drift q B C L) ⁻¹' (Fleet q B C)ᶜ
  have hc:IsCompact S:=isCompact_Icc.inter_right (fleet_open.isClosed_compl.preimage moving)
  have hn:Real.pi∈S:=by
    refine ⟨⟨Real.pi_pos.le,le_rfl⟩,fun hi=>?_⟩
    have h₁:=h.trace
    have h₂:0<tr (spun q B C L Real.pi) 0:=hi.trace
    simp only [spun,trace_zero,finish,trace,Prod.fst_neg,Prod.snd_neg] at h₁ h₂
    linarith
  obtain ⟨t,⟨ht,he⟩,hm⟩:=hc.exists_isLeast ⟨_,hn⟩
  have hp:0<t:=ht.1.lt_of_ne (by rintro rfl;apply he;change Ship _;rwa [begin])
  refine ⟨t,hp,?_,he⟩
  intro s hs
  by_contra! hn
  exact hs.2.not_ge (hm ⟨⟨hs.1,hs.2.le.trans ht.2⟩,hn⟩)

namespace Run
variable (h:Run q B C L t)
include h
theorem joined (hs:s∈Ico 0 t):JoinedIn U (poly q B C L) (spun q B C L s):=by
  have hi:JoinedIn (Icc 0 s) (0:ℝ) s:=((convex_Icc 0 s:Convex ℝ _).isPathConnected ⟨0,le_rfl,hs.1⟩).joinedIn 0 ⟨le_rfl,hs.1⟩ s ⟨hs.1,le_rfl⟩
  have hh:spun q B C L '' Icc 0 s ⊆ U:=by
    rintro _ ⟨u,hu,rfl⟩;exact (h.before u ⟨hu.1,hu.2.trans_lt hs.2⟩).reg
  simpa only [spun,begin] using (hi.map live.continuousOn).mono hh
theorem approach (he:JoinedIn U f (poly q B C L)):drift q B C L t∈closure (mates f q B C):=by
  apply mem_closure_of_tendsto ((moving.tendsto t).mono_left (nhdsWithin_le_nhds (s:=Iio t)))
  filter_upwards [Ioo_mem_nhdsLT h.pos] with s hs
  exact ⟨h.before s ⟨hs.1.le,hs.2⟩,he.trans (h.joined ⟨hs.1.le,hs.2⟩)⟩
theorem comes (hq:q<0) (hc:0<C):Comes (spun q B C L t):=by
  have hn:=mul_neg_of_neg_of_pos hq hc
  obtain ⟨s,⟨hs,hs'⟩,he⟩:=((show ∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioo 0 t from Ioo_mem_nhdsGT h.pos).and
    (visible (B:=B) hq hc)).exists
  have hh:=h.before (t + -s) ⟨by linarith,by linarith⟩
  rw [drift_add hn] at hh
  exact ⟨_,Ship.pull hh (transform hn) (by rw [dM hn];norm_num),backwards hn he⟩
end Run

end Chambers.Rock.Marina
