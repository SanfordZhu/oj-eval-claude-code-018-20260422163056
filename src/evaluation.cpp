/**
 * @file evaluation.cpp
 * @brief Expression evaluation implementation for the Scheme interpreter
 * @author luke36
 * 
 * This file implements evaluation methods for all expression types in the Scheme
 * interpreter. Functions are organized according to ExprType enumeration order
 * from Def.hpp for consistency and maintainability.
 */

#include "value.hpp"
#include "expr.hpp" 
#include "RE.hpp"
#include "syntax.hpp"
#include <cstring>
#include <vector>
#include <map>
#include <climits>

extern std::map<std::string, ExprType> primitives;
extern std::map<std::string, ExprType> reserved_words;

Value Fixnum::eval(Assoc &e) { // evaluation of a fixnum
    return IntegerV(n);
}

Value RationalNum::eval(Assoc &e) { // evaluation of a rational number
    return RationalV(numerator, denominator);
}

Value StringExpr::eval(Assoc &e) { // evaluation of a string
    return StringV(s);
}

Value True::eval(Assoc &e) { // evaluation of #t
    return BooleanV(true);
}

Value False::eval(Assoc &e) { // evaluation of #f
    return BooleanV(false);
}

Value MakeVoid::eval(Assoc &e) { // (void)
    return VoidV();
}

Value Exit::eval(Assoc &e) { // (exit)
    return TerminateV();
}

Value Unary::eval(Assoc &e) { // evaluation of single-operator primitive
    return evalRator(rand->eval(e));
}

Value Binary::eval(Assoc &e) { // evaluation of two-operators primitive
    return evalRator(rand1->eval(e), rand2->eval(e));
}

Value Variadic::eval(Assoc &e) { // evaluation of multi-operator primitive
    std::vector<Value> args;
    args.reserve(rands.size());
    for (auto &ex : rands) args.push_back(ex->eval(e));
    return evalRator(args);
}

Value Var::eval(Assoc &e) { // evaluation of variable
    Value matched_value = find(x, e);
    if (matched_value.get() == nullptr) {
        if (primitives.count(x)) {
            static std::map<ExprType, std::pair<Expr, std::vector<std::string>>> primitive_map = {
                {E_VOID,     {Expr(new MakeVoid()), {}}},
                {E_EXIT,     {Expr(new Exit()), {}}},
                {E_BOOLQ,    {Expr(new IsBoolean(Expr(new Var("parm")))), {"parm"}}},
                {E_INTQ,     {Expr(new IsFixnum(Expr(new Var("parm")))), {"parm"}}},
                {E_NULLQ,    {Expr(new IsNull(Expr(new Var("parm")))), {"parm"}}},
                {E_PAIRQ,    {Expr(new IsPair(Expr(new Var("parm")))), {"parm"}}},
                {E_PROCQ,    {Expr(new IsProcedure(Expr(new Var("parm")))), {"parm"}}},
                {E_SYMBOLQ,  {Expr(new IsSymbol(Expr(new Var("parm")))), {"parm"}}},
                {E_STRINGQ,  {Expr(new IsString(Expr(new Var("parm")))), {"parm"}}},
                {E_DISPLAY,  {Expr(new Display(Expr(new Var("parm")))), {"parm"}}},
                {E_PLUS,     {Expr(new PlusVar({})),  {}}},
                {E_MINUS,    {Expr(new MinusVar({})), {}}},
                {E_MUL,      {Expr(new MultVar({})),  {}}},
                {E_DIV,      {Expr(new DivVar({})),   {}}},
                {E_MODULO,   {Expr(new Modulo(Expr(new Var("parm1")), Expr(new Var("parm2")))), {"parm1","parm2"}}},
                {E_EXPT,     {Expr(new Expt(Expr(new Var("parm1")), Expr(new Var("parm2")))), {"parm1","parm2"}}},
                {E_EQQ,      {Expr(new EqualVar({})), {}}},
            };
            auto it = primitive_map.find(primitives[x]);
            if (it != primitive_map.end()) {
                Assoc env2 = e;
                for (auto &p : it->second.second) env2 = extend(p, VoidV(), env2);
                return it->second.first->eval(env2);
            }
        }
        throw RuntimeError("undefined variable is undefined in the current scope");
    }
    return matched_value;
}

static Value addValues(const Value &a, const Value &b) {
    if (a->v_type == V_INT && b->v_type == V_INT) {
        int x = dynamic_cast<Integer*>(a.get())->n;
        int y = dynamic_cast<Integer*>(b.get())->n;
        return IntegerV(x + y);
    }
    int an, ad, bn, bd;
    if (a->v_type == V_INT) { an = dynamic_cast<Integer*>(a.get())->n; ad = 1; }
    else if (a->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(a.get()); an = r->numerator; ad = r->denominator; }
    else throw(RuntimeError("Wrong typename"));
    if (b->v_type == V_INT) { bn = dynamic_cast<Integer*>(b.get())->n; bd = 1; }
    else if (b->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(b.get()); bn = r->numerator; bd = r->denominator; }
    else throw(RuntimeError("Wrong typename"));
    return RationalV(an*bd + bn*ad, ad*bd);
}

static Value subValues(const Value &a, const Value &b) {
    if (a->v_type == V_INT && b->v_type == V_INT) {
        int x = dynamic_cast<Integer*>(a.get())->n;
        int y = dynamic_cast<Integer*>(b.get())->n;
        return IntegerV(x - y);
    }
    int an, ad, bn, bd;
    if (a->v_type == V_INT) { an = dynamic_cast<Integer*>(a.get())->n; ad = 1; }
    else if (a->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(a.get()); an = r->numerator; ad = r->denominator; }
    else throw(RuntimeError("Wrong typename"));
    if (b->v_type == V_INT) { bn = dynamic_cast<Integer*>(b.get())->n; bd = 1; }
    else if (b->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(b.get()); bn = r->numerator; bd = r->denominator; }
    else throw(RuntimeError("Wrong typename"));
    return RationalV(an*bd - bn*ad, ad*bd);
}

static Value mulValues(const Value &a, const Value &b) {
    if (a->v_type == V_INT && b->v_type == V_INT) {
        int x = dynamic_cast<Integer*>(a.get())->n;
        int y = dynamic_cast<Integer*>(b.get())->n;
        return IntegerV(x * y);
    }
    int an, ad, bn, bd;
    if (a->v_type == V_INT) { an = dynamic_cast<Integer*>(a.get())->n; ad = 1; }
    else if (a->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(a.get()); an = r->numerator; ad = r->denominator; }
    else throw(RuntimeError("Wrong typename"));
    if (b->v_type == V_INT) { bn = dynamic_cast<Integer*>(b.get())->n; bd = 1; }
    else if (b->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(b.get()); bn = r->numerator; bd = r->denominator; }
    else throw(RuntimeError("Wrong typename"));
    return RationalV(an*bn, ad*bd);
}

static Value divValues(const Value &a, const Value &b) {
    int bn, bd;
    if (b->v_type == V_INT) { bn = dynamic_cast<Integer*>(b.get())->n; bd = 1; }
    else if (b->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(b.get()); bn = r->numerator; bd = r->denominator; }
    else throw(RuntimeError("Wrong typename"));
    if (bn == 0) throw(RuntimeError("Division by zero"));
    int an, ad;
    if (a->v_type == V_INT) { an = dynamic_cast<Integer*>(a.get())->n; ad = 1; }
    else if (a->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(a.get()); an = r->numerator; ad = r->denominator; }
    else throw(RuntimeError("Wrong typename"));
    return RationalV(an*bd, ad*bn);
}

Value Plus::evalRator(const Value &rand1, const Value &rand2) { // +
    return addValues(rand1, rand2);
}

Value Minus::evalRator(const Value &rand1, const Value &rand2) { // -
    return subValues(rand1, rand2);
}

Value Mult::evalRator(const Value &rand1, const Value &rand2) { // *
    return mulValues(rand1, rand2);
}

Value Div::evalRator(const Value &rand1, const Value &rand2) { // /
    return divValues(rand1, rand2);
}

Value Modulo::evalRator(const Value &rand1, const Value &rand2) { // modulo
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int dividend = dynamic_cast<Integer*>(rand1.get())->n;
        int divisor = dynamic_cast<Integer*>(rand2.get())->n;
        if (divisor == 0) {
            throw(RuntimeError("Division by zero"));
        }
        return IntegerV(dividend % divisor);
    }
    throw(RuntimeError("modulo is only defined for integers"));
}

Value PlusVar::evalRator(const std::vector<Value> &args) { // + with multiple args
    if (args.empty()) return IntegerV(0);
    Value acc = args[0];
    for (size_t i = 1; i < args.size(); ++i) acc = addValues(acc, args[i]);
    return acc;
}

Value MinusVar::evalRator(const std::vector<Value> &args) { // - with multiple args
    if (args.empty()) throw(RuntimeError("Wrong number of arguments for -"));
    if (args.size() == 1) {
        Value zero = IntegerV(0);
        return subValues(zero, args[0]);
    }
    Value acc = args[0];
    for (size_t i = 1; i < args.size(); ++i) acc = subValues(acc, args[i]);
    return acc;
}

Value MultVar::evalRator(const std::vector<Value> &args) { // * with multiple args
    if (args.empty()) return IntegerV(1);
    Value acc = args[0];
    for (size_t i = 1; i < args.size(); ++i) acc = mulValues(acc, args[i]);
    return acc;
}

Value DivVar::evalRator(const std::vector<Value> &args) { // / with multiple args
    if (args.empty()) throw(RuntimeError("Wrong number of arguments for /"));
    if (args.size() == 1) {
        Value one = IntegerV(1);
        return divValues(one, args[0]);
    }
    Value acc = args[0];
    for (size_t i = 1; i < args.size(); ++i) acc = divValues(acc, args[i]);
    return acc;
}

Value Expt::evalRator(const Value &rand1, const Value &rand2) { // expt
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int base = dynamic_cast<Integer*>(rand1.get())->n;
        int exponent = dynamic_cast<Integer*>(rand2.get())->n;
        
        if (exponent < 0) {
            throw(RuntimeError("Negative exponent not supported for integers"));
        }
        if (base == 0 && exponent == 0) {
            throw(RuntimeError("0^0 is undefined"));
        }
        
        long long result = 1;
        long long b = base;
        int exp = exponent;
        
        while (exp > 0) {
            if (exp % 2 == 1) {
                result *= b;
                if (result > INT_MAX || result < INT_MIN) {
                    throw(RuntimeError("Integer overflow in expt"));
                }
            }
            b *= b;
            if (b > INT_MAX || b < INT_MIN) {
                if (exp > 1) {
                    throw(RuntimeError("Integer overflow in expt"));
                }
            }
            exp /= 2;
        }
        
        return IntegerV((int)result);
    }
    throw(RuntimeError("Wrong typename"));
}

//A FUNCTION TO SIMPLIFY THE COMPARISON WITH INTEGER AND RATIONAL NUMBER
int compareNumericValues(const Value &v1, const Value &v2) {
    if (v1->v_type == V_INT && v2->v_type == V_INT) {
        int n1 = dynamic_cast<Integer*>(v1.get())->n;
        int n2 = dynamic_cast<Integer*>(v2.get())->n;
        return (n1 < n2) ? -1 : (n1 > n2) ? 1 : 0;
    }
    else if (v1->v_type == V_RATIONAL && v2->v_type == V_INT) {
        Rational* r1 = dynamic_cast<Rational*>(v1.get());
        int n2 = dynamic_cast<Integer*>(v2.get())->n;
        int left = r1->numerator;
        int right = n2 * r1->denominator;
        return (left < right) ? -1 : (left > right) ? 1 : 0;
    }
    else if (v1->v_type == V_INT && v2->v_type == V_RATIONAL) {
        int n1 = dynamic_cast<Integer*>(v1.get())->n;
        Rational* r2 = dynamic_cast<Rational*>(v2.get());
        int left = n1 * r2->denominator;
        int right = r2->numerator;
        return (left < right) ? -1 : (left > right) ? 1 : 0;
    }
    else if (v1->v_type == V_RATIONAL && v2->v_type == V_RATIONAL) {
        Rational* r1 = dynamic_cast<Rational*>(v1.get());
        Rational* r2 = dynamic_cast<Rational*>(v2.get());
        int left = r1->numerator * r2->denominator;
        int right = r2->numerator * r1->denominator;
        return (left < right) ? -1 : (left > right) ? 1 : 0;
    }
    throw RuntimeError("Wrong typename in numeric comparison");
}

Value Less::evalRator(const Value &rand1, const Value &rand2) { // <
    int c = compareNumericValues(rand1, rand2);
    return BooleanV(c < 0);
}

Value LessEq::evalRator(const Value &rand1, const Value &rand2) { // <=
    int c = compareNumericValues(rand1, rand2);
    return BooleanV(c <= 0);
}

Value Equal::evalRator(const Value &rand1, const Value &rand2) { // =
    int c = compareNumericValues(rand1, rand2);
    return BooleanV(c == 0);
}

Value GreaterEq::evalRator(const Value &rand1, const Value &rand2) { // >=
    int c = compareNumericValues(rand1, rand2);
    return BooleanV(c >= 0);
}

Value Greater::evalRator(const Value &rand1, const Value &rand2) { // >
    int c = compareNumericValues(rand1, rand2);
    return BooleanV(c > 0);
}

Value LessVar::evalRator(const std::vector<Value> &args) { // < with multiple args
    if (args.size() < 2) throw(RuntimeError("Wrong number of arguments for <"));
    for (size_t i = 1; i < args.size(); ++i) if (!(compareNumericValues(args[i-1], args[i]) < 0)) return BooleanV(false);
    return BooleanV(true);
}

Value LessEqVar::evalRator(const std::vector<Value> &args) { // <= with multiple args
    if (args.size() < 2) throw(RuntimeError("Wrong number of arguments for <="));
    for (size_t i = 1; i < args.size(); ++i) if (!(compareNumericValues(args[i-1], args[i]) <= 0)) return BooleanV(false);
    return BooleanV(true);
}

Value EqualVar::evalRator(const std::vector<Value> &args) { // = with multiple args
    if (args.size() < 2) throw(RuntimeError("Wrong number of arguments for ="));
    for (size_t i = 1; i < args.size(); ++i) if (!(compareNumericValues(args[i-1], args[i]) == 0)) return BooleanV(false);
    return BooleanV(true);
}

Value GreaterEqVar::evalRator(const std::vector<Value> &args) { // >= with multiple args
    if (args.size() < 2) throw(RuntimeError("Wrong number of arguments for >="));
    for (size_t i = 1; i < args.size(); ++i) if (!(compareNumericValues(args[i-1], args[i]) >= 0)) return BooleanV(false);
    return BooleanV(true);
}

Value GreaterVar::evalRator(const std::vector<Value> &args) { // > with multiple args
    if (args.size() < 2) throw(RuntimeError("Wrong number of arguments for >"));
    for (size_t i = 1; i < args.size(); ++i) if (!(compareNumericValues(args[i-1], args[i]) > 0)) return BooleanV(false);
    return BooleanV(true);
}

Value Cons::evalRator(const Value &rand1, const Value &rand2) { // cons
    return PairV(rand1, rand2);
}

Value ListFunc::evalRator(const std::vector<Value> &args) { // list function
    Value lst = NullV();
    for (int i = (int)args.size()-1; i >= 0; --i) lst = PairV(args[i], lst);
    return lst;
}

static bool isProperList(const Value &v) {
    if (v->v_type == V_NULL) return true;
    if (v->v_type != V_PAIR) return false;
    const Value *cur = &v;
    while ((*cur)->v_type == V_PAIR) {
        const Pair* p = dynamic_cast<Pair*>((*cur).get());
        cur = &p->cdr;
    }
    return (*cur)->v_type == V_NULL;
}

Value IsList::evalRator(const Value &rand) { // list?
    return BooleanV(isProperList(rand));
}

Value Car::evalRator(const Value &rand) { // car
    if (rand->v_type != V_PAIR) throw(RuntimeError("car expects pair"));
    return dynamic_cast<Pair*>(rand.get())->car;
}

Value Cdr::evalRator(const Value &rand) { // cdr
    if (rand->v_type != V_PAIR) throw(RuntimeError("cdr expects pair"));
    return dynamic_cast<Pair*>(rand.get())->cdr;
}

Value SetCar::evalRator(const Value &rand1, const Value &rand2) { // set-car!
    if (rand1->v_type != V_PAIR) throw(RuntimeError("set-car! expects pair"));
    dynamic_cast<Pair*>(rand1.get())->car = rand2;
    return VoidV();
}

Value SetCdr::evalRator(const Value &rand1, const Value &rand2) { // set-cdr!
    if (rand1->v_type != V_PAIR) throw(RuntimeError("set-cdr! expects pair"));
    dynamic_cast<Pair*>(rand1.get())->cdr = rand2;
    return VoidV();
}

Value IsEq::evalRator(const Value &rand1, const Value &rand2) { // eq?
    // Check if type is Integer
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        return BooleanV((dynamic_cast<Integer*>(rand1.get())->n) == (dynamic_cast<Integer*>(rand2.get())->n));
    }
    // Check if type is Boolean
    else if (rand1->v_type == V_BOOL && rand2->v_type == V_BOOL) {
        return BooleanV((dynamic_cast<Boolean*>(rand1.get())->b) == (dynamic_cast<Boolean*>(rand2.get())->b));
    }
    // Check if type is Symbol
    else if (rand1->v_type == V_SYM && rand2->v_type == V_SYM) {
        return BooleanV((dynamic_cast<Symbol*>(rand1.get())->s) == (dynamic_cast<Symbol*>(rand2.get())->s));
    }
    // Check if type is Null or Void
    else if ((rand1->v_type == V_NULL && rand2->v_type == V_NULL) ||
             (rand1->v_type == V_VOID && rand2->v_type == V_VOID)) {
        return BooleanV(true);
    } else {
        return BooleanV(rand1.get() == rand2.get());
    }
}

Value IsBoolean::evalRator(const Value &rand) { // boolean?
    return BooleanV(rand->v_type == V_BOOL);
}

Value IsFixnum::evalRator(const Value &rand) { // number?
    return BooleanV(rand->v_type == V_INT);
}

Value IsNull::evalRator(const Value &rand) { // null?
    return BooleanV(rand->v_type == V_NULL);
}

Value IsPair::evalRator(const Value &rand) { // pair?
    return BooleanV(rand->v_type == V_PAIR);
}

Value IsProcedure::evalRator(const Value &rand) { // procedure?
    return BooleanV(rand->v_type == V_PROC);
}

Value IsSymbol::evalRator(const Value &rand) { // symbol?
    return BooleanV(rand->v_type == V_SYM);
}

Value IsString::evalRator(const Value &rand) { // string?
    return BooleanV(rand->v_type == V_STRING);
}

Value Begin::eval(Assoc &e) {
    Value last = VoidV();
    for (auto &ex : es) last = ex->eval(e);
    return last;
}

static Value quoteSyntax(const Syntax &s, Assoc &env) {
    if (auto num = dynamic_cast<Number*>(s.get())) return IntegerV(num->n);
    if (auto rat = dynamic_cast<RationalSyntax*>(s.get())) return RationalV(rat->numerator, rat->denominator);
    if (dynamic_cast<TrueSyntax*>(s.get())) return BooleanV(true);
    if (dynamic_cast<FalseSyntax*>(s.get())) return BooleanV(false);
    if (auto sym = dynamic_cast<SymbolSyntax*>(s.get())) return SymbolV(sym->s);
    if (auto str = dynamic_cast<StringSyntax*>(s.get())) return StringV(str->s);
    if (auto lst = dynamic_cast<List*>(s.get())) {
        // Special dotted handling: last dot before last element
        // Build list by reading elements; if a dot appears in penultimate position, treat cdr as that element
        std::vector<Value> elems;
        bool dotted = false;
        Value tail = NullV();
        for (size_t i = 0; i < lst->stxs.size(); ++i) {
            auto symdot = dynamic_cast<SymbolSyntax*>(lst->stxs[i].get());
            if (symdot && symdot->s == ".") {
                if (i == 0 || i != lst->stxs.size()-2) throw RuntimeError("illegal dotted list");
                dotted = true;
                tail = quoteSyntax(lst->stxs.back(), env);
                break;
            }
            elems.push_back(quoteSyntax(lst->stxs[i], env));
        }
        Value res = dotted ? tail : NullV();
        for (int i = (int)elems.size()-1; i >= 0; --i) res = PairV(elems[i], res);
        return res;
    }
    return VoidV();
}

Value Quote::eval(Assoc& e) {
    return quoteSyntax(s, e);
}

Value AndVar::eval(Assoc &e) { // and with short-circuit evaluation
    Value last = BooleanV(true);
    for (auto &ex : rands) {
        Value v = ex->eval(e);
        if (v->v_type == V_BOOL && dynamic_cast<Boolean*>(v.get())->b == false) return BooleanV(false);
        last = v;
    }
    return last;
}

Value OrVar::eval(Assoc &e) { // or with short-circuit evaluation
    Value last = BooleanV(false);
    for (auto &ex : rands) {
        Value v = ex->eval(e);
        if (!(v->v_type == V_BOOL && dynamic_cast<Boolean*>(v.get())->b == false)) return v;
        last = v;
    }
    return last;
}

Value Not::evalRator(const Value &rand) { // not
    bool isFalse = (rand->v_type == V_BOOL) && !dynamic_cast<Boolean*>(rand.get())->b;
    return BooleanV(isFalse);
}

Value If::eval(Assoc &e) {
    Value c = cond->eval(e);
    bool truthy = !(c->v_type == V_BOOL && !dynamic_cast<Boolean*>(c.get())->b);
    return (truthy ? conseq : alter)->eval(e);
}

Value Cond::eval(Assoc &env) {
    for (auto &cl : clauses) {
        if (cl.empty()) continue;
        Value pred = cl[0]->eval(env);
        bool truthy = !(pred->v_type == V_BOOL && !dynamic_cast<Boolean*>(pred.get())->b);
        if (truthy) {
            if (cl.size() == 1) return pred;
            Value last = VoidV();
            for (size_t i = 1; i < cl.size(); ++i) last = cl[i]->eval(env);
            return last;
        }
    }
    return VoidV();
}

Value Lambda::eval(Assoc &env) {
    return ProcedureV(x, e, env);
}

Value Apply::eval(Assoc &e) {
    Value proc = rator->eval(e);
    if (proc->v_type != V_PROC) {throw RuntimeError("Attempt to apply a non-procedure");}
    Procedure* clos_ptr = dynamic_cast<Procedure*>(proc.get());
    std::vector<Value> args;
    for (auto &ex : rand) args.push_back(ex->eval(e));
    if (args.size() != clos_ptr->parameters.size()) throw RuntimeError("Wrong number of arguments");
    Assoc param_env = clos_ptr->env;
    for (size_t i = 0; i < clos_ptr->parameters.size(); ++i) param_env = extend(clos_ptr->parameters[i], args[i], param_env);
    return clos_ptr->e->eval(param_env);
}

Value Define::eval(Assoc &env) {
    Value val = e->eval(env);
    modify(var, val, env);
    env = extend(var, val, env);
    return SymbolV(var);
}

Value Let::eval(Assoc &env) {
    Assoc env1 = env;
    for (auto &b : bind) env1 = extend(b.first, b.second->eval(env), env1);
    return body->eval(env1);
}

Value Letrec::eval(Assoc &env) {
    Assoc env1 = env;
    for (auto &b : bind) env1 = extend(b.first, Value(nullptr), env1);
    Assoc env2 = env1;
    std::vector<Value> vals;
    vals.reserve(bind.size());
    for (auto &b : bind) vals.push_back(b.second->eval(env2));
    for (size_t i = 0; i < bind.size(); ++i) modify(bind[i].first, vals[i], env2);
    return body->eval(env2);
}

Value Set::eval(Assoc &env) {
    Value v = find(var, env);
    if (v.get() == nullptr) throw RuntimeError("set!: undefined variable");
    Value newv = e->eval(env);
    modify(var, newv, env);
    return VoidV();
}

Value Display::evalRator(const Value &rand) { // display function
    if (rand->v_type == V_STRING) {
        String* str_ptr = dynamic_cast<String*>(rand.get());
        std::cout << str_ptr->s;
    } else {
        rand->show(std::cout);
    }
    
    return VoidV();
}
