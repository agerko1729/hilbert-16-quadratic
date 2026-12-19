import PorticoFern261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Local
open Hinge.Pier (Yard)
open FourCycles.Confinement (HasRay ZeroTrace Signed)
open RootsChart
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode)
variable {H:Signed (field f) 0} {B:Half H} {r s:ℝ} {u:Data}
open FourCycles.Focus.General (F6 F8)
def rest (H:Signed (field f) 0) (n:ℕ):=rem (front H) (fun _ _=>0) (fun _ _=>0) n
lemma rest_eq (n:ℕ) (g:Coeff) (x:ℝ):rest H n (g,x)=remove^[2*n] (fun r=>front H (g,r)) x:=by
  exact congrFun (diagonal (f:=front H) (x:=g) (k:=n) (fun _ _=>rfl) (fun _ _=>rfl)) x
lemma rest_jet (n:ℕ) (g:Coeff):rest H n (g,0)=Hopf.jet H (mark g) (2*n):=rest_eq _ _ _
lemma rest_cont (H:Signed (field f) 0) (n:ℕ):ContinuousAt (rest H n) (f,0):=by
  have ht:Chain n (front H) (fun _ _=>0) (fun _ _=>0) f:=
    ⟨fun _=>(an_front H).contDiffAt,fun _ _ _=>contDiffAt_const,fun _ _ _=>contDiffAt_const,fun _ _=>rfl,fun _ _=>rfl⟩
  exact (ht.smooth_rem le_rfl 1).continuousAt
lemma removed (F:ℝ→ℝ) (n:ℕ) (h:∀i<n,coeff i F=0) (hx:x≠0):F x=x^n*(remove^[n] F) x:=by
  induction n generalizing F with
  | zero=>simp
  | succ n ih=>
    have he:F 0=0:=h 0 (by omega)
    have hi (i:ℕ) (hi:i<n):coeff i (remove F)=0:=by
      simpa only [coeff,iterate_succ_apply] using h (i+1) (by omega)
    have hv:=ih (remove F) hi
    rw [iterate_succ_apply,pow_succ',mul_assoc,←hv,remove,dslope_of_ne _ hx,slope_def_field,he,sub_zero,sub_zero,mul_div_cancel₀ _ hx]
lemma normalized (n:ℕ) (h:∀i<2*n,Hopf.jet H (mark g) i=0) (hx:x≠0):front H (g,x)=x^(2*n)*rest H n (g,x):=by
  rw [rest_eq];exact removed (fun r=>front H (g,r)) _ h hx
def Quill (u:Data):=Data.Tower u ∧ -(1/5)<Data.heat u
lemma weak (u:Data):ZeroTrace (field (Data.model u)) 0:=Hopf.zeroTrace Data.trace (Data.det0.symm ▸ zero_lt_one)
lemma jets (H:Signed (field (Data.model u)) 0):∀ᶠz in 𝓝 u,Quill z→
    (∀i<4,Hopf.jet H (mark (Data.model z)) i=0) ∧ Hopf.jet H (mark (Data.model z)) 4<0:=by
  have hm:Continuous (fun u:Data=>mark (Data.model u)):=Data.continuous.prodMk continuous_const
  filter_upwards [(hm.tendsto _).eventually (Hopf.jet_form H)] with z hz hp
  have hv:=hp.1.second_neg hp.2
  have hi:=hz _ _ _ (F6 _ hp.1.first') hv.ne Data.zero (weak z)
  refine ⟨fun i h=>?_,?_⟩
  · rw [hi i h.le,zero_pow (by omega),zero_mul]
  rw [hi 4 le_rfl,Nat.sub_self,pow_zero,one_mul]
  exact mul_neg_of_pos_of_neg (Hopf.pref_pos _ _ (weak z)) hv
lemma Quill.dim (h:Quill u) (H:Signed (field (Data.model u)) 0):
    ∃r>0,∀ᶠv in 𝓝 u,Quill v→∀x∈Ioo 0 r,front H (Data.model v,x)<0:=by
  have hh:rest H 2 (Data.model u,0)<0:=(rest_jet _ _).trans_lt ((jets H).self_of_nhds h).2
  obtain ⟨r,hr,hg⟩:=FourCycles.Confinement.prod_radius ((rest_cont H 2).eventually_lt_const hh)
  refine ⟨r,hr,?_⟩
  filter_upwards [jets H,(Data.continuous.tendsto _).eventually hg] with v hv hg hp x hx
  rw [normalized 2 (hv hp).1 hx.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hx.1 _) (hg _ (by rw [abs_of_pos hx.1];exact hx.2))
lemma high_jet (h:Data.Tower u) (hv:Data.heat u= -(1/5)) (H:Signed (field (Data.model u)) 0):
    (∀i<6,Hopf.jet H (mark (Data.model u)) i=0) ∧ 0<Hopf.jet H (mark (Data.model u)) 6:=by
  obtain ⟨hs,ht⟩:=h.highest hv
  have hi:=(Hopf.jet_form H).self_of_nhds _ _ _ (F8 _ h.first' hs) ht.ne' Data.zero (weak u)
  change ∀i≤6,Hopf.jet H (mark (Data.model u)) i=_ at hi
  refine ⟨fun i h=>?_,?_⟩
  · rw [hi i h.le,zero_pow (by omega),zero_mul]
  rw [hi 6 le_rfl,Nat.sub_self,pow_zero,one_mul]
  exact mul_pos (Hopf.pref_pos _ _ (weak u)) ht
lemma high_front (h:Data.Tower u) (hv:Data.heat u= -(1/5)) (H:Signed (field (Data.model u)) 0):
    ∀ᶠx in 𝓝[>] (0:ℝ),0<front H (Data.model u,x):=by
  obtain ⟨ha,hb⟩:=high_jet h hv H
  have he:0<rest H 3 (Data.model u,0):=hb.trans_eq (rest_jet 3 _).symm
  have hi:Continuous (fun x:ℝ=>(Data.model u,x)):=by fun_prop
  filter_upwards [((hi.tendsto 0).eventually ((rest_cont H 3).eventually_const_lt he)).filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with x he hp
  rw [normalized 3 ha (show 0<x from hp).ne'];exact mul_pos (pow_pos hp _) he
end Local
end Chambers.Portico
