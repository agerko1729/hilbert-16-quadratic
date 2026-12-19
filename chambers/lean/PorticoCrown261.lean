import PorticoFlit261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Sprig
variable {Z Y:Plane→ℝ} {X:ℝ→ℝ} {d:Coeff} {u z:Data}
variable {b:SetUp} {r a e m l:ℝ}
def frame:Set (Plane×Plane):=ball ×ˢ ((Icc 0 1 ×ˢ Icc 0 1) ∩ {p:Plane|p.1+p.2=1})
lemma cf:IsCompact frame:=(isCompact_sphere _ _).prod
  ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_eq (continuous_fst.add continuous_snd) continuous_const))
def outer (b:SetUp) (r:ℝ):={p:Plane×Plane|r*p.2.1≤‖dot b p‖}
lemma cd:Continuous (uncurry dot):=by unfold dot uncurry knot;fun_prop
lemma co:IsClosed (outer b r):=isClosed_le (continuous_const.mul continuous_snd.fst)
    ((cd.comp (continuous_const.prodMk continuous_id)).norm)
lemma uncenter (hl:0<l) {p:Plane×Plane} (hp:p∈frame) (hq:p∈outer b l):dot b p≠0:=by
  intro hn
  change l*p.2.1≤‖dot b p‖ at hq
  rw [hn,norm_zero] at hq
  have hi:p.2.1=0:=le_antisymm (nonpos_of_mul_nonpos_right hq hl) hp.2.1.1.1
  have ht:p.2.2=1:=by have:=hp.2.2;change p.2.1+p.2.2=1 at this;linarith
  rw [dot,hi,ht,zero_smul,one_smul,zero_add] at hn;exact nn hp.1 hn
lemma nonflat (hh:axis t p=0) (hn:p≠0):p.2≠0:=by
  intro hk;apply hn
  rw [axis,hk,mul_zero,sub_zero] at hh
  exact Prod.ext hh hk
lemma positive (h:Stem Z) (hk:Axis Z b t r a e) (ha:0<a) (he:0<e) (hn:m≠0)
    (hm:∀p,axis t p=0→axis t (vel (F b) p)=m*p.2*(p.2-(knot b).2))
    (hl:0<l):∃y,∀z∈frame∩outer b l,0<project (vent Z b t y) b z:=by
  have hv:Continuous (project Z b):=by
    change Continuous (fun z=>project Z b z)
    simp_rw [hk.project];unfold core axis dot;fun_prop
  have hy:Continuous (correction b t):=by unfold correction axis vel hom jac act tr;fun_prop
  have ht:Continuous (clear b t):=by unfold clear beam high low A;fun_prop
  obtain ⟨y,_,h'⟩:=careful (cf.inter_right co) hv ht (by
    rintro ⟨v,p⟩ ⟨hv,hp⟩
    have hu:=uncenter hl hv hp
    have hd:=core_pos (r:=r) ha he hu
    rw [hk.project]
    refine ⟨mul_nonneg (sq_nonneg _) hd.le,fun hh=>?_⟩
    have hi:axis t v=0:=sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_right hd.ne')
    have hh:axis t (dot b (v,p))=0:=by
      have hj:=hk.1;simp [dot,axis] at hi hj ⊢;linear_combination p.1*hj+p.2*hi
    have ha:=nonflat hi (nn hv.1)
    have hb:=nonflat hh hu
    rw [cleanup hi hk.1 hm];positivity)
  exact ⟨y,fun _ hz=>(updated h _).symm ▸ h' _ hz⟩
lemma raised (h:Stem Z) (hb:det (F b) (knot b)≠0) (he:vel (F b) (knot b)=0)
    (hs:∀z∈frame∩outer b l,0<project (adjust Z b) b z)
    (hp:l≤‖p‖) (hn:p≠knot b):0<flux (F b) (D b) (adjust Z b) p:=by
  let i:=p-knot b
  have hi:i≠0:=sub_ne_zero.mpr hn
  let t:=1/(1+‖i‖)
  have ht:0<t:=by unfold t;positivity
  have hq:0<t*‖i‖:=mul_pos ht (norm_pos_iff.mpr hi)
  have ha:t+t*‖i‖=1:=by unfold t;field_simp
  have hy:knot b+‖i‖ • ray i=p:=by rw [recovered hi];unfold i;abel
  let v:= (ray i,(t,t*‖i‖))
  have hj:v∈frame:=⟨on_sphere hi,⟨⟨ht.le,by change t≤1;linarith⟩,⟨hq.le,by change t*‖i‖≤1;linarith⟩⟩,ha⟩
  have hh:v∈outer b l:=by
    change l*t≤‖t • knot b+(t*‖i‖) • ray i‖
    rw [←smul_smul,←smul_add,hy,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_comm l t]
    exact mul_le_mul_of_nonneg_left hp ht.le
  have hm:=selected h hb he (p:=(t,t*‖i‖)) ht hq (hs v ⟨hj,hh⟩)
  simpa only [mul_div_cancel_left₀ _ ht.ne',hy] using hm
lemma near (h:Stem Z) (hk:Axis Z b t r a e) (ha:0<a) (he:0<e) (hn:m≠0)
    (hm:∀p,axis t p=0→axis t (vel (F b) p)=m*p.2*(p.2-(knot b).2))
    (hl:0<l) (hd:det (F b) (knot b)≠0) (hz:vel (F b) (knot b)=0) (hr:tr (F b) (knot b)≠0):
    ∀ᶠc in 𝓝 b,vel (F c) (knot c)=0→∃W,Stem W ∧ W (knot c)=0 ∧ ∀p,l≤‖p‖→p≠knot c→0<flux (F c) (D c) W p:=by
  obtain ⟨y,hy⟩:=positive h hk ha he hn hm hl
  let Y:=vent Z b t y
  have hY:Stem Y:=h.add skew
  have hZ:adjust Y b=Y:=retain h hk hz (hk.zero hz hr)
  have hh:∀ᶠc in 𝓝 b,∀z∈frame,z∈outer c l→0<project (adjust Y c) c z:=by
    apply cf.eventually_forall_of_forall_eventually
    intro z hu
    by_cases ht:z∈outer b l
    · have hf:0<project (adjust Y b) b z:=by rw [hZ];exact hy z ⟨hu,ht⟩
      exact ((hY.cp hd z).eventually_const_lt hf).mono fun _ h _=>h
    have hi:Continuous (fun q:SetUp×(Plane×Plane)=>l*q.2.2.1):=by fun_prop
    exact ((cd.norm.continuousAt (x:=(b,z))).eventually_lt hi.continuousAt (lt_of_not_ge ht)).mono fun _ h hh=>(h.not_ge hh).elim
  have hi:Continuous (fun q:SetUp=>det (F q) (knot q)):=by unfold det F knot;fun_prop
  filter_upwards [hh,hi.continuousAt.eventually_ne hd] with c hc hn hf
  exact ⟨_,hY.adjusted,zero,fun _ hp hn'=>raised hY hn hf (fun z hz=>hc z hz.1 hz.2) hp hn'⟩
end Sprig
end Chambers.Portico
