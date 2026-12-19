import PorticoLocal261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open FourCycles Confinement
variable {P V:Plane→Plane} {R a b:ℝ} {S:Set Space} {d:Coeff}
theorem Lift.inscribed (h:Lift f d K V) (J:Set Plane) (ha:closure (inner K)⊆interior J):
    ∀ᶠk in 𝓝 ((0,d):Key),hold (warp V k.1) R K⊆J:=by
  have ht:∀ᶠk in 𝓝 ((0,d):Key),∀p∈Metric.closedBall (0:Plane) R,warp V k.1 p∈closure (inner K)→p∈J:=by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro p _
    by_cases hp:p∈closure (inner K)
    · exact ((continuous_snd.tendsto ((0,d),p)).eventually (mem_interior_iff_mem_nhds.mp (ha hp))).mono fun _ h _=>h
    rw [←stand (V:=V) (p:=p)] at hp
    exact ((h.cp.tendsto ((0,d),p)).eventually (isClosed_closure.isOpen_compl.mem_nhds hp)).mono fun _ h hh=>(h hh).elim
  exact ht.mono fun _ h _ hp=>h _ hp.1 hp.2
theorem Lift.held (h:Lift f d K V) (e:Guard f K) (he:(zeros f).Finite) (hx:HasRay (field f) 0 x) (hu:x<ret f x)
    (hv:ret f x<y) (hm:peg y∈inner K) (ha:closure (inner K)⊆interior (Chambers.Lift.up ⁻¹' S)):
    ∀ᶠk:Key in 𝓝 (0,d),0<k.1→(0:Plane)∈(field (path f k)).good→
      ∃u≥x,Lower (path f k) u ∧ Limit.AffineLocal.Stays (path f k) S (peg u):=by
  obtain ⟨R,hR⟩:=e.compact_inner.isBounded.subset_ball (0:Plane)
  have hi:=h.inscribed (R:=R) _ ha
  have hp:Continuous (path f):=by unfold path;fun_prop
  have ht:Tendsto (fun k:Key=>ret (path f k) x) (𝓝 (0,d)) (𝓝 (ret f x)):=
    (steady e.base hx).tendsto.comp (by simpa only [start] using hp.tendsto (0,d))
  have ha:Continuous (fun u:Key×ℝ=>warp V u.1.1 (peg u.2)):=
    h.cp.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hb:∀ᶠk:Key in 𝓝 (0,d),∀r∈Icc x y,warp V k.1 (peg r)∈inner K:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r hr
    have hh:=aim hm (hx.pos.trans_le hr.1) hr.2
    rw [←stand (V:=V) (p:=peg r)] at hh
    exact (ha.tendsto ((0,d),r)).eventually ((inner_open e.finiteSize.isClosed).mem_nhds hh)
  filter_upwards [h.raised e hR he,hb,hi,ht.eventually_const_lt hu,ht.eventually_lt_const hv] with k ha hb hi hu hv hp hg
  have hg':vel (path f k) 0=0:=(field_eval ..).symm.trans hg.1
  have hd:=ha hp hg'
  obtain ⟨u,hu,hu',hw⟩:=hd.lower hg hx.pos hu (by
    intro t h₁
    have hh:=aim hm (hx.pos.trans_le h₁.1) (h₁.2.trans hv.le)
    exact Wall.part ⟨hR (subset_closure hh),hb _ ⟨h₁.1,h₁.2.trans hv.le⟩⟩)
  exact ⟨u,hu,hw,hw.held hd hg' hu' (fun _ hp=>hi hp)⟩
def clock (f:Coeff):Coeff:=![f 6,f 7,f 8,f 9,f 10,f 11,-f 0,-f 1,-f 2,-f 3,-f 4,-f 5]
lemma clock_value:vel (clock f) p= -perp (vel f p):=by ext <;> simp [vel,hom,perp,clock];ring
lemma clock_flux:flux f (clock f) 0 p=Affine.sq (vel f p):=by
  rw [flux,clock_value];simp [Affine.wedge,Affine.sq,perp];ring
lemma clock_current (hf:(zeros f).Finite):Current f (clock f) 0 K:=by
  refine ⟨fun _=>⟨0,contDiff_const,by simp [Affine.wedge]⟩,contDiff_const,?_,?_,fun _ _ _=>rfl⟩
  · intro p;rw [clock_flux];unfold Affine.sq;positivity
  apply hf.subset;intro p hp
  have ht:=hp.2;rw [clock_flux] at ht
  by_contra hn;exact (sq_pos hn).ne' ht
theorem good_near (h:(0:Plane)∈(field f).good):∀ᶠg:Coeff in 𝓝 f,vel g 0=0→(0:Plane)∈(field g).good:=by
  have hc:Continuous (fun f:Coeff=>tr f 0^2-4*det f 0):=by unfold tr det;fun_prop
  have hp:tr f 0^2-4*det f 0<0:=by rw [←field_trace,←field_det,sub_neg];exact h.2
  filter_upwards [hc.continuousAt.eventually_lt_const hp] with g hh he
  exact ⟨(field_eval ..).trans he,by rw [field_trace,field_det];exact sub_neg.mp hh⟩
theorem approach (h:Guard f K) (hr:Corners.Room f 0) (hm:(0:Plane)∈(field f).good)
    (hs:Spark f K) (ha:closure (inner K)⊆interior (Chambers.Lift.up ⁻¹' S)):
    ∃r> (0:ℝ),∃ᶠg in 𝓝 f,∃u≥r,Lower g u ∧ Limit.AffineLocal.Stays g S (peg u):=by
  obtain ⟨x,y,hx,hu,hv,hs⟩:=hs
  have hf: (zeros f).Finite:=Zeros.finite (leading_of_good_infinity hr.inf) hr.simple
  obtain ⟨V,hV⟩:= (clock_current hf).lift h hr.simple hf
  let g:=fun t:ℝ=>path f (t,clock f)
  have hc:Continuous g:=by unfold g path;fun_prop
  have hG:Tendsto g (𝓝[>] 0) (𝓝 f):=by simpa [g] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have hd:Tendsto (fun t:ℝ=>(t,clock f)) (𝓝[>] 0) (𝓝 (0,clock f)):=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨x,hx.pos,hG.frequently (Eventually.frequently ?_)⟩
  filter_upwards [hd.eventually (hV.held h hf hx hu hv hs ha),hG.eventually (good_near hm),eventually_mem_nhdsWithin] with t ht hg hp
  apply ht hp;apply hg
  have h₀:=h.base
  simp [vel,hom,Prod.ext_iff] at h₀
  simp [g,path,vel,hom,clock,h₀.1,h₀.2];exact h₀
end Chambers.Portico
